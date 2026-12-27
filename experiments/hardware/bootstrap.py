"""Recompute all paired 95% intervals displayed in Fig. 5 and the two comparisons in Appendix C."""
from csv import DictReader
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
DRAW = np.random.default_rng(716785).integers(100, size=(10_000, 100))


def read(path):
    with (ROOT/path).open(newline="") as f:
        return list(DictReader(f))


def estimates(records, key, k):
    group = {int(r["id"]):float(r[key]) for r in records if r["scheme"]==k and int(r["id"])<100}
    values = np.array([group[i] for i in range(100)])
    return np.median(values[DRAW],axis=1)


def verify(row, values, prefix=""):
    expected = [float(row[prefix+key]) for key in ("lo95","hi95")]
    np.testing.assert_allclose(np.quantile(values,[.025,.975]),expected,rtol=0.,atol=1e-10)


def curves(directory):
    grid = read("three/grid.csv" if directory=="three" else "neutral/three/grid.csv")
    curves = {(float(r["p2"]),r["scheme"]):r for r in read(directory + "/curves.csv")}
    paired = {(float(r["p2"]),r["baseline"]):r for r in read(directory + "/paired.csv")}
    assert len(curves)==69 and len(paired)==44
    for rate in sorted(set(float(r["p2"]) for r in grid)):
        if rate==0:
            continue
        subset = [r for r in grid if float(r["p2"])==rate]
        draws = {}
        for k in ("qis","zxz","qsd"):
            draws[k] = estimates(subset,"avg",k)
            verify(curves[rate,k],draws[k])
        for base in ("zxz","qsd"):
            verify(paired[rate,base],1-(1-draws["qis"])/(1-draws[base]))
    print(directory, "22 rates, 3 curves, 2 paired comparisons per rate passed.")


def bars():
    ions = read("three/ion_breakdown/per_target.csv")
    atoms = read("neutral/three_combined.csv")
    for r in read("three/ion_breakdown/summary.csv"):
        verify(r,estimates(ions,"vsz",r["scheme"]),"vsz_")
    for r in read("neutral/breakdown.csv"):
        verify(r,1-estimates(atoms,"avg_local",r["scheme"]),"with_local_")
    print("All 6 solid-bar intervals passed.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    curves("three")
    curves("neutral")
    bars()
