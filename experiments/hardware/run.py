"""Simulate three-qubit pulses in an isolated working copy."""
import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", OMP_NUM_THREADS="1",
           VECLIB_MAXIMUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")


def stage(work, full):
    for name in ["three", "neutral"]:
        shutil.copytree(ROOT / name, work / name,
                        ignore=shutil.ignore_patterns("*.so", "*.pyc", "__pycache__", "maps"))
    for name in ["ion_replay.py", "plot.py", "check.py", "bounds.py", "bootstrap.py"]:
        if (ROOT / name).exists():
            shutil.copy2(ROOT / name, work / name)
    if full:
        # A fresh run cannot use any previously calculated score or witness.
        for sub in ["three", "neutral"]:
            for path in (work / sub).rglob("*"):
                if path.suffix in (".csv", ".npy") or path.name in ("checks.json", "independent.json",
                                                                    "check_extras.json", "crosscheck.json"):
                    path.unlink()
    ENV["XDG_CACHE_HOME"] = str(work / ".cache")
    ENV["MPLCONFIGDIR"] = str(work / ".mpl-cache")


def run(work, full, jobs):
    def command(*args, cwd=work):
        print("+", *args, flush=True)
        subprocess.run(args, cwd=cwd, env=ENV, check=True)

    def py(path, *args):
        file = work / path
        command(sys.executable, "-B", file.name, *args, cwd=file.parent)

    stage(work, full)
    py("check.py", "--inputs")
    command("sh", "build.sh", cwd=work / "three")
    py("three/full_heis/check_packet.py")
    if not full:
        py("three/run_ions.py", "--smoke")
        py("three/full_heis/score.py")
        with (work / "three/full_heis/main.csv").open() as f:
            rows = list(csv.DictReader(f))
        assert len(rows) == 3 and all(0 < float(r["avg"]) <= 1 for r in rows)
        py("neutral/three/run_neutral.py", "--smoke", "--jobs", jobs)
        print("Smoke test passed for 6 targets, 3 circuits per target and both models.")
        return

    py("three/run_ions.py", "--jobs", jobs)
    py("three/full_heis/score.py")
    py("three/independent.py")
    py("ion_replay.py")
    py("three/summarize.py")
    py("three/ion_breakdown/breakdown.py")
    py("neutral/three/run_neutral.py", "--jobs", jobs)
    py("neutral/replay.py", "--jobs", jobs)
    py("neutral/extras.py")
    py("neutral/three/check_extras.py")
    py("neutral/summarize.py")
    py("check.py")
    py("bootstrap.py")
    py("plot.py")
    print("Completed. Results and Figure 5 are in", work)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("smoke", "full"))
    parser.add_argument("--out", type=Path, help="New output directory, required for full")
    parser.add_argument("--jobs", choices=("1","2"), default="2",
                        help="Worker count for the two main channel simulations")
    args = parser.parse_args()
    if args.out:
        work = args.out.resolve()
        if any(sub in work.parents for sub in (ROOT / "three", ROOT / "neutral")):
            parser.error("Choose a new directory outside the two source subdirectories.")
        work.mkdir(parents=True, exist_ok=False)
        run(work, args.mode == "full", args.jobs)
    elif args.mode == "full":
        parser.error("full requires --out PATH (choose a new directory)")
    else:
        with tempfile.TemporaryDirectory(prefix="su8-smoke-") as tmp:
            run(Path(tmp), False, args.jobs)
