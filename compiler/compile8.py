"""Compile an 8 by 8 rational matrix to a CZZD word at precision p."""

import argparse
import json
import os
import subprocess
import time
from fractions import Fraction
from pathlib import Path

import checker
import wire

base = Path(__file__).resolve().parent


def _rational(target):
    cols, den = checker._target(target)
    return (
        format(den, "x")
        + " "
        + " ".join(format(t, "x") for row in zip(*cols) for z in row for t in z)
    )


class Engine:
    """Stream independent requests to a single compiler process."""

    def __init__(self, trace=False, audit=False, binary=None):
        env = os.environ.copy()
        if trace:
            env["PARITY_TRACE"] = "1"
        if audit:
            env["PARITY_AUDIT"] = "1"
        binary = binary or (base.parent / "build" / "compile8")
        self.worker = subprocess.Popen(
            [str(binary)], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.worker.stdin.close()
        self.worker.stdout.close()
        rc = self.worker.wait()
        if rc and exc[0] is None:
            raise RuntimeError(f"worker exited with {rc}")

    def run(self, target, p, rad=None, *, replay=False, work=0, warm=32):
        if type(p) is not int or p < 1:
            raise ValueError("expected p >= 1")
        if rad is not None and not 0 <= rad <= Fraction(1, 1 << (p + 37)):
            raise ValueError("the certified input radius must be at most 2^(-p-37)")
        if rad == 0:
            checker._su8(*checker._target(target))
        start = time.perf_counter()
        data = f"{p} {work} {warm} " + _rational(target) + "\n"
        self.worker.stdin.write(data.encode("ascii"))
        self.worker.stdin.flush()
        line = self.worker.stdout.readline()
        if not line:
            raise RuntimeError("compiler exited before returning the word")
        item = json.loads(line)
        if item["p"] != p or len(item["packet"]) != wire.length(p):
            raise ArithmeticError("invalid stream length")
        ratio = Fraction((item["steps"] << 27) + 140, 1 << 44)
        b = ratio / (1 << p)
        if not ratio < Fraction(263, 1000):
            raise ArithmeticError("native distance check failed")
        item.update(
            native_s=item["sec"],
            sec=time.perf_counter() - start,
            length=len(item["packet"]),
            bound=checker._text(b),
            fraction=float(ratio),
        )
        if replay:
            start = time.perf_counter()
            v = wire.check(item["packet"], target, p, rad)
            if checker._ratio(v["bound"]) != b:
                raise ArithmeticError("independent certificate mismatch")
            item.update(replay_s=time.perf_counter() - start)
        return item


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("target", type=Path)
    a.add_argument("p", type=int)
    a.add_argument("output", type=Path)
    a.add_argument(
        "--radius",
        type=checker._ratio,
        help="external operator-norm promise, default 2^(-p-37). 0 tests exact SU(8)",
    )
    a.add_argument("--trace", action="store_true")
    a.add_argument(
        "--replay",
        action="store_true",
        help="add a second pass with the independent Python verifier",
    )
    a.add_argument(
        "--audit",
        action="store_true",
        help="also run exact reconstruction, and cross-check any Cayley projection",
    )
    opt = a.parse_args()
    if opt.output.exists():
        a.error("choose a new path for the bit string")
    with Engine(trace=opt.trace, audit=opt.audit) as engine:
        row = engine.run(checker._read(opt.target), opt.p, opt.radius, replay=opt.replay)
    with opt.output.open("x") as fp:
        fp.write(row.pop("packet") + "\n")
    if not opt.trace:
        row = {k: row[k] for k in ("p", "length", "bound", "sec")}
    print(json.dumps(row, indent=2))


if __name__ == "__main__":
    main()
