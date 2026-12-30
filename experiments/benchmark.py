"""Accuracy and running time for Fig. 4."""

from fractions import Fraction
from subprocess import PIPE, Popen

import numpy as np
import targets
import wire
from common import BUILD, RUNS, write
from compile8 import Engine
from lbfgs import driver
from norms import error_interval


def precision(worker):
    digits = sorted([*range(10, 251, 10), 12, 27])
    cases = [(i, p) for i in range(3) for p in digits] + [
        (504, p) for p in (10, 27, 70, 130, 190, 250)
    ]
    inputs = {k: targets.rational(*k) for k in cases}
    times = {k: [] for k in cases}
    first = {}
    for i in (0, 2, 4):
        worker.run(targets.rational(i)[0], 27)
    for trial in range(4):
        for k in cases if trial % 2 == 0 else reversed(cases):
            target, radius = inputs[k]
            record = worker.run(target, k[1], radius)
            assert first.setdefault(k, record)["packet"] == record["packet"]
            times[k].append(record["sec"])
    rows = []
    for i, p in cases:
        k = i, p
        target, radius = inputs[k]
        word = first[k]["packet"]
        b = float(Fraction(wire.check(word, target, p, radius)["bound"]))
        lo, hi = error_interval(word, target, radius, p)
        assert hi <= b < 0.263 * 2.0**-p
        rows.append(
            dict(
                target=i,
                family="near" if i == 504 else "Haar",
                p=p,
                op=(lo + hi) / 2,
                op_lo=lo,
                op_hi=hi,
                b=b,
                envelope=0.263 * 2.0**-p,
                wall_s=np.median(times[k]),
                **{f"trial{t + 1}_s": s for t, s in enumerate(times[k])},
            )
        )
    return rows


def binary(x):
    n, d = x.as_integer_ratio()
    k = d.bit_length() - 1
    assert 1 << k == d
    return f"{n} {k}"


def certify(proc, i, target, starts):
    """Reconstruct the 16 optimized circuits from their binary64 angles."""
    values = (
        binary(Fraction(x, target["denominator"]))
        for pair in zip(target["real_numerators"], target["imag_numerators"])
        for z in zip(*pair)
        for x in z
    )
    print(i, *values, file=proc.stdin)
    for row, angles in starts:
        print(int(row["hit"]), *map(binary, angles), file=proc.stdin)
    proc.stdin.flush()
    for j, (row, _) in enumerate(starts, 1):
        tid, idx, hit, precision = map(int, proc.stdout.readline().split())
        assert (tid, idx, hit) == (i, j, int(row["hit"]))


def compare(worker, n=64):
    worker.run(targets.rational(110)[0], 27)
    driver.solve(driver.start(110, 0), targets.target(110), 100)
    paired = []
    trials = []
    with Popen([str(BUILD / "angle-test")], text=True, stdin=PIPE, stdout=PIPE) as proc:
        for i in range(n):
            target, radius = targets.rational(i)
            assert radius < Fraction(1, 1 << 64)
            u = targets.target(i)
            starts = []
            for method in ("lb", "czzd") if i % 2 else ("czzd", "lb"):
                if method == "czzd":
                    result = worker.run(target, 27, radius)
                else:
                    for j in range(16):
                        v, x = driver.solve(driver.start(i, j), u, 8000)
                        v.update(id=i, start=j + 1, hit=v["op"] < 2**-27)
                        starts.append((v, x))
            wire.check(result["packet"], target, 27, radius)
            certify(proc, i, target, starts)
            logs = [row for row, _ in starts]
            trials.extend(logs)
            first = next((v["start"] for v in logs if v["hit"]), None)
            elapsed = sum(v["seconds"] for v in logs[:first]) if first else None
            paired.append(
                dict(
                    id=i,
                    compiler_s=result["sec"],
                    first_success_s=elapsed,
                    first_success_start=first,
                    all16_s=sum(v["seconds"] for v in logs),
                    best_op=min(v["op"] for v in logs),
                    successes=sum(v["hit"] for v in logs),
                )
            )
            print(f"Target {i}: first success {first}", flush=True)
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("angle verification failed")
    return paired, trials


def main():
    out = RUNS / "timing"
    with Engine() as worker:
        write(out / "precision.csv", precision(worker))
        pairs, starts = compare(worker)
    write(out / "starts.csv", starts)
    write(out / "benchmark.csv", pairs)
    if not all(r["successes"] for r in pairs):
        raise RuntimeError("Some targets had no successful start. See benchmark.csv.")
    for key in ("compiler_s", "first_success_s", "all16_s", "first_success_start"):
        print(key, np.median([v[key] for v in pairs]))


if __name__ == "__main__":
    main()
