"""Validate the three-qubit archives, Figure 5 and Appendix C. Python standard library only."""
from csv import DictReader
from bounds import threshold_percent
import argparse
from zipfile import ZipFile
from math import isclose
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent
SCHEMES = ("qis", "zxz", "qsd")
IDS = {*range(100), 500, 501, 502, 503, 600}
# Table C.4. Each row contains gate counts and average fidelities in percent.
TABLE = {
    "Haar": ((8,19,20), (94.216,90.034,89.546), (91.891,90.031,89.540)),
    502: ((8,18,19), (94.428,90.532,90.037), (92.171,90.525,90.031)),
    600: ((8,19,20), (94.044,90.044,89.544), (91.047,90.035,89.541)),
    503: ((8,19,19), (94.396,90.050,90.039), (91.982,90.036,90.036)),
    500: ((8,8,17), (94.814,95.657,91.038), (92.988,95.655,91.030)),
    501: ((8,10,15), (94.253,94.606,92.041), (92.488,94.603,92.036)),
}


def rows(*filenames):
    out = []
    for name in filenames:
        with (ROOT / name).open(newline="") as f:
            out.extend(DictReader(f))
    return out


def index(data, key):
    result = {key(r): r for r in data}
    assert len(data) == len(result), "duplicate record"
    return result


def match(a, b):
    assert isclose(float(a), float(b), rel_tol=0., abs_tol=1e-10), (a, b)


def records(*names):
    return index(rows(*names), lambda r: (int(r["id"]), r["scheme"]))


def mid(data, scheme, key):
    return median(float(data[i,scheme][key]) for i in range(100))


def thresholds():
    # Substitute all three curves back into the corresponding fidelity equality.
    for m, dep in [(19,True),(14,True),(14,False)]:
        previous = -1
        for j in range(501):
            r = .9*(j/500)/100
            t = threshold_percent(r,m,dep)/100
            assert previous < t
            previous = t
            if dep:
                left = 1/8 + 7/8*(1-8*t/7)**8*(1-8e-4/7)**9
                right = (12+60*(1-4*r/3)**m)/72
            else:
                left = (1-9*t/8)**8*(1-1.5e-4)**27
                right = (40+32*(1-2.5*r)**m)/72
            match(left,right)
    print("Figure 5(a): 501 points on each of the three signed threshold curves.")


def inputs():
    expected = {
        ROOT / 'three' / ('full_heis' if i == 600 else '') / 'inputs' / scheme / f'{i}.npz'
        for i in IDS for scheme in SCHEMES
    }
    actual = set((ROOT / 'three').glob('inputs/*/*.npz'))
    actual.update((ROOT / 'three/full_heis').glob('inputs/*/*.npz'))
    if actual != expected:
        raise ValueError(f"Unexpected or missing pulse files: {actual ^ expected}")
    for path in sorted(actual):
        with ZipFile(path) as pulse:
            assert sorted(pulse.namelist()) == ['local.npy', 'phase.npy', 'theta.npy'], path
            assert pulse.testzip() is None, path
    print(f"Checked {len(actual)} pulse sequences.")


def platform(ions):
    label = "ion" if ions else "atom"
    directory = "three" if ions else "neutral"
    grids = ("three/grid.csv","three/full_heis/grid.csv") if ions else ("neutral/three/grid.csv",)
    mains = ("three/main.csv","three/full_heis/main.csv") if ions else ("neutral/three/main.csv",)
    replay = ("three/independent.csv","three/full_heis/independent.csv") if ions else ("neutral/replay3.csv",)
    main = records(*mains)
    cross = records(*replay)
    grid = index(rows(*grids), lambda r: (int(r["id"]),r["scheme"],float(r["p2"])))
    curves = index(rows(directory + "/curves.csv"), lambda r: (r["scheme"], float(r["p2"])))
    paired = index(rows(directory + "/paired.csv"), lambda r: (r["baseline"], float(r["p2"])))
    rates = {p for i,k,p in grid}
    assert len(rates) == 23 and 0. in rates and min(rates-{0.}) == .0002 and max(rates) == .01
    assert len(grid) == 7245 and len(main) == len(cross) == 315
    assert len(curves) == 69 and len(paired) == 44
    for i in IDS:
        for k in SCHEMES:
            r = main[i,k]
            match(r["avg"], grid[i,k,.005]["avg"])
            match(r["avg"], cross[i,k]["avg"])
            match(r["avg"], (8*float(r["process"])+1)/9)
            match(grid[i,k,0.]["avg"], 1.)
            lo,hi = float(r["lo"]), float(r["hi"])
            assert 0 <= lo <= hi <= float(r["avg"])+1e-10 and hi-lo < 0.00065
            if ions:
                match(hi,cross[i,k]["witness"])
            for p in rates:
                assert 0 <= float(grid[i,k,p]["avg"]) <= 1+1e-10
    for i,(counts,ion,atom) in TABLE.items():
        for j,k in enumerate(SCHEMES):
            group = range(100) if i == "Haar" else [i]
            assert all(float(main[q,k]["layers"]) == counts[j] for q in group)
            value = median(float(main[q,k]["avg"]) for q in group)
            assert round(100*value,3) == (ion if ions else atom)[j], (i,k,value)
    for p in sorted(rates):
        avg = {}
        for k in SCHEMES:
            avg[k] = [float(grid[i,k,p]["avg"]) for i in range(100)]
            entry = curves[k,p]
            match(entry["avg"],median(avg[k]))
            assert float(entry["lo95"])-1e-10 <= median(avg[k]) <= float(entry["hi95"])+1e-10
        if not p:
            continue
        for k in ("zxz","qsd"):
            assert all(x > y for x,y in zip(avg["qis"], avg[k]))
            change = 1-(1-median(avg["qis"]))/(1-median(avg[k]))
            rec = paired[k,p]
            match(change, rec["relative_gain" if ions else "gain"])
            assert int(rec["n_avg_wins" if ions else "wins"]) == 100
            if p == .005 and k == "zxz":
                stats = tuple(round(100*float(v),2) for v in (change, rec["lo95"], rec["hi95"]))
                assert stats == ((41.96,41.44,42.37) if ions else (18.66,17.23,21.16))
    wins = sum(float(main[i,"qis"]["lo"]) > float(main[i,"zxz"]["avg"]) for i in range(100))
    assert wins == (100 if ions else 80)
    print(f"{label}: 7,245 circuit-rate records, 2,200 paired Haar comparisons. Minimum vs average: {wins}/100.")
    return main


def breakdown(ions, atoms):
    switches = records("three/ion_breakdown/per_target.csv")
    ion_bar = index(rows("three/ion_breakdown/summary.csv"), lambda r:r["scheme"])
    atom_bar = index(rows("neutral/breakdown.csv"),lambda r:r["scheme"])
    data = records("neutral/three_combined.csv")
    extras = records("neutral/extras.csv")
    assert len(switches) == 300 and len(data) == len(extras) == 315
    for i,k in atoms:
        for key in ("avg","avg_local","avg_local_move","zone_avg","zone_local"):
            match(data[i,k][key],extras[i,k][key])
        for key in ("avg","avg_dephase","avg_relax","lo","hi"):
            match(data[i,k][key],atoms[i,k][key])
        if i < 100:
            match(switches[i,k]["vsz"],1-float(ions[i,k]["avg"]))
    for k in SCHEMES:
        v0,vs,vz,vsz = (mid(switches,k,key) for key in ("v0","vs","vz","vsz"))
        phase = (vz-v0+vsz-vs)/2
        for key,value in {"phase":phase, "scattering":vsz-v0-phase, "vsz":vsz}.items():
            match(ion_bar[k][key], value)
        base,dr,dp,local,move = (1-mid(data,k,key) for key in
                               ("avg","avg_relax","avg_dephase","avg_local","avg_local_move"))
        decay = (dr+base-dp)/2
        for key,value in {"phase":base-decay,"decay":decay,"local":local-base,
                          "shuttle":move-local,"base":base,"with_local":local,"with_move":move}.items():
            match(atom_bar[k][key],value)
    for key,x0,y0,reduction in [("avg",91.891,90.031,18.66),("avg_local",89.721,88.419,11.24),
                              ("avg_local_move",89.721,88.220,12.74),("zone_avg",91.891,85.482,44.14),
                              ("zone_local",89.721,82.738,40.45)]:
        x,y = (mid(data,k,key) for k in ("qis","zxz"))
        assert (round(100*x,3),round(100*y,3),round(100*(1-(1-x)/(1-y)),2)) == (x0,y0,reduction)
    print("Figure 5(b,c) and Tables C.2/C.4 passed. Median infidelity reductions: 41.96% and 18.66%.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', action='store_true', help='Check pulse files only.')
    args = parser.parse_args()
    inputs()
    if args.inputs:
        raise SystemExit(0)
    thresholds()
    breakdown(platform(True),platform(False))
