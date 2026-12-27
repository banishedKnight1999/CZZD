"""Clean Lean recheck. Run inside a prepared Mathlib environment.
    lake env python3 verify.py
or invoke Python directly with Lean 4.19.0 in PATH and the matching LEAN_PATH.
"""
from pathlib import Path
import concurrent.futures as cf
import os, sys, json, subprocess, tempfile, re, hashlib

root = Path(__file__).resolve().parent
os.chdir(root)
project = sorted(Path("SU8").glob("*.lean"))
out = Path(os.environ.get("SU8_AUDIT_DIR", "audit"))
out.mkdir(exist_ok=True)
version = subprocess.check_output(["lean","--version"],text=True).strip()
if "version 4.19.0," not in version:
    raise SystemExit("Use the pinned Lean 4.19.0 toolchain.")
print(version, flush=True)
(out / "failed.txt").unlink(missing_ok=True)
names = {}
relations = {}
locations = []
for f in project:
    raw = f.read_text(encoding="utf-8")
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b',raw):
        raise SystemExit(f"Unexpected proof escape in {f}")
    ns = re.findall(r'^namespace (SU8\.[A-Za-z0-9_]+)',raw,re.M)
    if not ns or len(set(ns)) != 1:
        raise SystemExit(f"Unknown namespace layout in {f}")
    names[f] = []
    clean = re.sub(r'/\-.*?\-/', lambda m: '\n'*m[0].count('\n'), raw, flags=re.S)
    path = []
    for i,line in enumerate(clean.splitlines(),1):
        add = re.match(r'^namespace (\S+)',line)
        end = re.match(r'^end (\S+)',line)
        if add: path.append(add[1])
        if end and path and end[1] == path[-1]: path.pop()
        m = re.match(r'^(?:theorem|lemma)\s+([^\s(:]+)',line)
        if m:
            full = '.'.join(path+[m[1]])
            names[f].append(full)
            locations.append((f.as_posix(),str(i),full))
    relations[f] = {Path("SU8", q + ".lean") for q in re.findall(r'^import SU8\.(\w+)',raw,re.M)}

if not project or len({k for f,n,k in locations})!=len(locations):
    raise SystemExit("Empty project or duplicate theorem in audit.")
imports = ''.join("import SU8."+f.stem+"\n" for f in project)
audit = 'import SU8\n\nset_option pp.universes false\n\n'+''.join(
    f'#check {n}\n#print axioms {n}\n\n' for f in project for n in names[f])
for p,expected in [(Path('SU8.lean'),imports),(Path('Audit.lean'),audit)]:
    if '--regenerate' in sys.argv:
        p.write_text(expected,encoding="utf-8")
    if p.read_text(encoding="utf-8") != expected:
        raise SystemExit(f"Audit is out of date for {p}. Inspect changes before regenerating.")
with tempfile.TemporaryDirectory(prefix="su8fresh-") as tmp:
    # Compile in a new empty directory, without importing local build artifacts.
    env = os.environ.copy()
    env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH','')
    def compile_file(f):
        dest = (Path(tmp)/f).with_suffix(".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        cmd = ['lean','-j2','-DwarningAsError=true','-o',str(dest),str(f)]
        p = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            (out/"failed.txt").write_text(p.stdout)
            print([x for x in p.stdout.splitlines() if "error:" in x][:20],flush=True)
            raise SystemExit("Lean failed on "+str(f))
        print("PASS",f,flush=True)
        return p.stdout
    checked = set()
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get("SU8_WORKERS","3"))) as pool:
        while checked != set(project):
            ready = [f for f in project if f not in checked and relations[f] <= checked]
            if not ready:raise SystemExit("Cyclic or unresolved local import")
            list(pool.map(compile_file,ready))
            checked.update(ready)
    compile_file(Path("SU8.lean"))
    workers = int(os.environ.get("SU8_WORKERS","3"))
    if workers == 1:
        log = compile_file(Path("Audit.lean"))
    else:
        # Split the already validated Audit.lean into batches of complete
        # (#check, #print axioms) commands. Preserve source order in the log.
        header = 'import SU8\n\nset_option pp.universes false\n\n'
        queries = [f'#check {n}\n#print axioms {n}\n\n' for _,_,n in locations]
        assert header+''.join(queries) == audit
        size = (len(queries)+workers*3-1)//(workers*3)
        def batch(i):
            src = Path(tmp)/f'AuditPart{i}.lean'
            src.write_text(header+''.join(queries[i:i+size]),encoding='utf-8')
            r=subprocess.run(['lean','-j2','-DwarningAsError=true',str(src)],env=env,
                         text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if r.returncode:
                (out/f'failed_{i}.txt').write_text(r.stdout)
                raise SystemExit('Failed on audit query starting at '+str(i))
            print('PASS Audit.lean',i+1,'to',min(len(queries),i+size),flush=True)
            return r.stdout
        with cf.ThreadPoolExecutor(max_workers=workers) as pool:
            log = ''.join(pool.map(batch,range(0,len(queries),size)))
    def run_check(args, filename):
        result = subprocess.run(["lean","-j2","-DwarningAsError=true",*args],env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (out/filename).write_text(result.stdout,encoding="utf-8")
        if result.returncode:
            raise SystemExit("Lean check failed. See " + str(out/filename))
        print("PASS"," ".join(args),flush=True)
        return result.stdout
    run_check(["CheckCoverage.lean"],"coverage.txt")
    replay=run_check(["--run","Replay.lean"],"replay.txt")
    for name in ("SU8.Coverage.eight","SU8.PhysicalAudit.matrix8_exact","SU8.PhysicalAudit.physical_coverage"):
        if "PASS "+name not in replay.splitlines():
            raise SystemExit("Missing replay check for " + name)
    if os.environ.get("SU8_KEEP_OLEAN"):
        import shutil
        dest=Path(os.environ["SU8_KEEP_OLEAN"]).resolve()
        dest.mkdir(parents=True,exist_ok=True)
        for obj in Path(tmp).rglob("*.olean"):
            path=dest/obj.relative_to(tmp)
            path.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(obj,path)
(out/'theorems.txt').write_text(log,encoding='utf-8')
standard = {'propext','Classical.choice','Quot.sound'}
deps = {}
for line in log.splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",line)
    pure = re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
    if m:deps[m[1]]=set(m[2].split(', '))
    if pure:deps[pure[1]]=set()
rows = ["source\tline\ttheorem\taxioms"]
for f,i,n in locations:
    if n not in deps or deps[n] - standard:
        raise SystemExit("Missing audit or unexpected dependency for "+n+" "+str(deps.get(n)))
    rows.append('\t'.join([f,i,n,', '.join(sorted(deps[n]))]))
(out/'index.tsv').write_text('\n'.join(rows)+'\n',encoding='utf-8')
summary = {"toolchain":version,"modules":len(project),"public_theorems":len(locations),
  "kernel_dependencies":sorted(set().union(*deps.values())),
  "counts":{f.stem:len(names[f]) for f in project},
  "sources_sha256":{str(f):hashlib.sha256(f.read_bytes()).hexdigest()
                  for f in project+[Path('SU8.lean'),Path('Audit.lean'),Path('CheckCoverage.lean'),Path('Replay.lean')]}}
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print("Verified",len(locations),"public theorem declarations in",len(project),"modules.")
print("Dependencies:",summary['kernel_dependencies'])
