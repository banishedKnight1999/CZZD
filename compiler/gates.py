"""Write exact gate parameters in time order from a manuscript bit string.
Every number is a numerator divided by d*sqrt(radical). The fixed ZZ is
physical here, with its compensating Z rotation removed from the last gate.
"""

import argparse
import json
from pathlib import Path

import checker as c
import wire


def physical(bits):
    blob = wire.decode(bits)
    p, sg, t = c.read_frame(blob)
    rows = [dict(after_layer=j, ZZ=[], local=[]) for j in range(9)]
    for j, m, k, nums, d, _ in c.factors(p, sg, t):
        rad = 1
        if not nums:
            c.need((j, m) == (6, 6), "fixed coupling")
            nums = (1, 1)
            rad = 2
        if k == 3:
            c.need((j, m) == (8, 4), "terminal Z")
            w, x, y, z = nums
            nums = (w + z, 0, 0, z - w)
            rad = 2
        label = "ZZ" if len(nums) == 2 else "local"
        wires = [q for q in [1, 2, 3] if m & (8 >> q)]
        c.need(sum(x * x for x in nums) == rad * d * d, "unit vector")
        # Hexadecimal strings allow arbitrarily large exact entries.
        rows[j][label].append(
            dict(wires=wires, num=[format(x, "x") for x in nums], d=format(d, "x"), radical=rad)
        )
    report = dict(
        p=p,
        format="CZZD-physical-v1",
        integer_base=16,
        convention="Coordinates num/(d*sqrt(radical)). Local order I,iX,iY,iZ. ZZ order I,iZZ. Sign absorbed into first local gate.",
        schedule="Increasing row number. Simultaneous ZZ first. Local gates then act in listed order on each wire.",
        rows=rows,
    )
    verify(report, bits)
    return report


def verify(report, bits):
    blob = wire.decode(bits)
    c.need(report["p"] == c.read_frame(blob)[0] and len(report["rows"]) == 9, "metadata")
    ops = []
    scale = 1
    for j, row in enumerate(report["rows"]):
        c.need(row["after_layer"] == j, "layer order")
        edges = []
        for label in ("ZZ", "local"):
            for q in row[label]:
                raw = tuple(int(x, 16) for x in q["num"])
                d = int(q["d"], 16)
                wr = q["wires"]
                m = sum(8 >> w for w in wr)
                c.need(len(wr) == len(set(wr)) and all(1 <= w <= 3 for w in wr), "wires")
                c.need(
                    d > 0
                    and q["radical"] in (1, 2)
                    and sum(x * x for x in raw) == q["radical"] * d * d,
                    "norm",
                )
                if label == "ZZ":
                    c.need(len(raw) == len(wr) == 2, "pair")
                    edges.append(m)
                    if (j, m) == (6, 6):
                        c.need(raw == (1, 1) and d == 1 and q["radical"] == 2, "pi/4")
                else:
                    c.need(len(raw) == 4 and len(wr) == 1, "local")
                ops.append((m, raw, d))
                scale *= q["radical"]
        c.need(
            edges == [m for m in (6, 5, 3) if j and (j, m) not in ((3, 5), (7, 6))], "ZZ schedule"
        )
    c.need(scale == 4, "radicals")
    columns, d = c.reconstruct(dict(operations=ops))
    W, D = c.reconstruct(c.decode(blob))
    c.need(
        D == d and columns == [[(2 * x, 2 * y) for x, y in col] for col in W],
        "physical circuit mismatch",
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("bits", type=Path)
    a.add_argument("json", type=Path)
    args = a.parse_args()
    bits = args.bits.read_text().strip()
    result = physical(bits)
    with args.json.open("x") as fp:
        print(json.dumps(result, indent=2), file=fp)
    verify(json.loads(args.json.read_text()), bits)
    print("Exact matrix equality verified. Eight layers, fixed ZZ angle pi/4.")
