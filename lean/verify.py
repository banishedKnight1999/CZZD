"""Compile the SU8 modules in a clean directory and check the proofs.

Run with lake env python3 verify.py. Use --regenerate after changing imports.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
OUT = Path(os.environ.get("SU8_AUDIT_DIR", "audit"))
WORKERS = int(os.environ.get("SU8_WORKERS", "3"))


def scan():
    """Index source declarations, including theorems with inline attributes."""
    graph, decls = {}, []
    for file in sorted(Path("SU8").glob("*.lean"), key=lambda p: p.stem):
        raw = file.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b", raw):
            raise SystemExit(f"Unexpected proof escape in {file}")
        imports = re.findall(r"^import SU8\.(\w+)", raw, re.M)
        graph[file.stem] = set(imports)
        source = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), raw, flags=re.S)
        ns = []
        for line_no, line in enumerate(source.splitlines(), 1):
            if m := re.match(r"^namespace (\S+)", line):
                ns.append(m[1])
            elif m := re.match(r"^end (\S+)", line):
                if ns and ns[-1] == m[1]:
                    ns.pop()
            elif m := re.match(r"^(?:@\[[^\]]+\]\s+)*(?:theorem|lemma)\s+([^\s(:]+)", line):
                name = ".".join([*ns, m[1]])
                if not name.startswith("SU8."):
                    raise SystemExit(f"Unrecognized declaration at {file}:{line_no}")
                decls.append((file.as_posix(), str(line_no), name))
    if not decls or len({n for _, _, n in decls}) != len(decls):
        raise SystemExit("Empty project or duplicate theorem in audit")
    return graph, decls


def check_imports(graph, regenerate):
    imported = set().union(*graph.values())
    if missing := imported - graph.keys():
        raise SystemExit(f"Missing SU8 modules: {sorted(missing)}")
    roots = (graph.keys() - imported) | {"PhysicalCoverage"}
    text = "".join(f"import SU8.{name}\n" for name in sorted(roots))
    file = Path("SU8.lean")
    if regenerate:
        file.write_text(text, encoding="utf-8")
    if file.read_text(encoding="utf-8") != text:
        raise SystemExit("SU8.lean is out of date. Check the imports and run with --regenerate.")


def lean(env, args, log, *, stack=65536, jobs=2):
    cmd = ["lean", f"-j{jobs}", f"-s{stack}", "-DwarningAsError=true", *args]
    p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding="utf-8")
    if p.returncode or re.search(r"PANIC|(?:error|warning):|[Kk]ernel exception", p.stdout):
        failure = OUT / f"failed-{log}.txt"
        failure.write_text(p.stdout, encoding="utf-8")
        raise SystemExit(f"Lean failed on {log}. See {failure}")
    print("PASS", log, flush=True)
    return p.stdout


def build(graph, env, tmp):
    def compile_file(name):
        path = Path("SU8", name) if name != "SU8" else Path(name)
        obj = (tmp / path).with_suffix(".olean")
        args = ["-o", str(obj), path.with_suffix(".lean").as_posix()]
        data = name in {"AnchorData", "ResidueData"}
        lean(env, args, name, stack=8192 if data else 65536,
             jobs=1 if data or name.startswith("Exterior") else 2)

    # Prioritize long chains of imports. Start a dependent as soon as its last
    # import has compiled, without waiting for unrelated jobs.
    (tmp / "SU8").mkdir()
    pending = {name: set(deps) for name, deps in graph.items()}
    users = {name: set() for name in graph}
    for name, deps in graph.items():
        for dep in deps:
            users[dep].add(name)
    height, leaves = {}, [n for n in graph if not users[n]]
    while leaves:
        n = leaves.pop()
        height[n] = 1 + max((height[v] for v in users[n]), default=0)
        leaves.extend(d for d in graph[n] if users[d] <= height.keys() and d not in height)
    if len(height) != len(graph):
        raise SystemExit("Cyclic SU8 imports")
    ready = {n for n in graph if not pending[n]}
    running = {}
    with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        while ready or running:
            for n in sorted(ready, key=lambda k: (-height[k], k))[:WORKERS - len(running)]:
                ready.remove(n)
                running[pool.submit(compile_file, n)] = n
            for job in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                job.result()
                n = running.pop(job)
                del pending[n]
                for user in users[n]:
                    pending[user].remove(n)
                    if not pending[user]:
                        ready.add(user)
    if pending:
        raise SystemExit(f"Unbuilt modules: {sorted(pending)}")
    compile_file("SU8")


def check_declarations(decls, env, tmp):
    # Keep the full collection of #check and #print commands in the temporary
    # directory. Separate Lean processes bound the memory used by each batch.
    def batch(start):
        part = tmp / f"Audit{start}.lean"
        queries = "".join(f"#check {n}\n#print axioms {n}\n" for _, _, n in decls[start:start + 160])
        part.write_text("import SU8\n\nset_option pp.universes false\n" + queries, encoding="utf-8")
        return lean(env, [str(part)], part.stem, stack=131072)

    with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
        log = "".join(pool.map(batch, range(0, len(decls), 160)))
    (OUT / "theorems.txt").write_text(log, encoding="utf-8")
    return write_index(decls, log)


def write_index(decls, log):
    deps = {}
    for line in log.splitlines():
        if m := re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", line):
            used = set(m[2].split(", "))
        elif m := re.fullmatch(r"'(.+)' does not depend on any axioms", line):
            used = set()
        else:
            continue
        if m[1] in deps:
            raise SystemExit(f"Duplicate axiom report for {m[1]}")
        deps[m[1]] = used
    if extra := deps.keys() - {name for _, _, name in decls}:
        raise SystemExit(f"Unexpected axiom reports: {sorted(extra)}")
    rows = ["source\tline\ttheorem\taxioms"]
    for file, number, name in decls:
        if name not in deps or deps[name] - STANDARD:
            raise SystemExit(f"Missing or unexpected dependencies for {name}: {deps.get(name)}")
        rows.append("\t".join([file, number, name, ", ".join(sorted(deps[name]))]))
    (OUT / "index.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    return sorted(set().union(*deps.values()))


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="update SU8.lean before compiling")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True, encoding="utf-8").strip()
    if "version 4.19.0," not in version:
        raise SystemExit("Use the pinned Lean 4.19.0 toolchain.")
    print(version, flush=True)
    OUT.mkdir(exist_ok=True, parents=True)
    (OUT / "summary.json").unlink(missing_ok=True)
    graph, decls = scan()
    check_imports(graph, args.regenerate)
    files = [Path("SU8", n + ".lean") for n in graph] + [
        Path(n) for n in ("SU8.lean", "CheckCoverage.lean", "Audit.lean", "Replay.lean")]
    def hashes():
        return {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    initial = hashes()
    print(f"{len(graph)} modules, {len(decls)} public theorems", flush=True)
    with tempfile.TemporaryDirectory(prefix="su8-") as work:
        tmp = Path(work)
        env = os.environ.copy()
        env["LEAN_PATH"] = work + os.pathsep + env.get("LEAN_PATH", "")
        build(graph, env, tmp)
        for source, target in [("CheckCoverage", "coverage.txt"), ("Audit", "audit.txt")]:
            log = lean(env, [source + ".lean"], source, stack=131072)
            (OUT / target).write_text(log, encoding="utf-8")
        axioms = check_declarations(decls, env, tmp)
        replay = lean(env, ["--run", "Replay.lean"], "Replay", stack=131072)
        (OUT / "replay.txt").write_text(replay, encoding="utf-8")
        for name in ["Coverage.eight", "PhysicalAudit.matrix8_exact", "PhysicalAudit.physical_coverage",
                     "EndToEnd.theorem2_bit", "EndToEnd.checker_sound"]:
            if "PASS SU8." + name not in replay.splitlines():
                raise SystemExit(f"Missing replay check for {name}")
        if hashes() != initial or set(Path("SU8").glob("*.lean")) != set(files[:-4]):
            raise SystemExit("Source files changed during verification")
        if dest := os.environ.get("SU8_KEEP_OLEAN"):
            for obj in tmp.rglob("*.olean"):
                path = Path(dest) / obj.relative_to(tmp)
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(obj, path)
    report = {"toolchain": version, "modules": len(graph), "public_theorems": len(decls),
              "kernel_dependencies": axioms, "sources_sha256": initial}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {len(decls)} public theorems in {len(graph)} modules.")
    print("Dependencies:", axioms)


if __name__ == "__main__":
    main()
