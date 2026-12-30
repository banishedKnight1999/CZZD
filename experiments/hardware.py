"""Average and minimum state fidelities for Fig. 5 and Tables D.2 to D.4."""

from math import ceil, floor

import controls as C
import models as M
import numpy as np
import ppt
import serial
import special
import targets
import witness
from common import RUNS, write
from compile8 import Engine
from endpoints import CASES
from norms import error_interval
from pulses import pulses
from resources import resources


def bounds(S, ident, i):
    T = M.BASIS @ S @ M.BD
    J = T.reshape(8, 8, 8, 8).transpose(0, 2, 1, 3).reshape(64, 64)
    assert np.max(abs(J - J.conj().T)) < 1e-10 and np.linalg.eigvalsh(J)[0] > -1e-10
    info, x = witness.pure(T, n=12, seed=61393 + 5 * i, its=180)
    hi = float(info["witness"])
    lo = float(np.linalg.eigvalsh(ppt.primal((T + T.conj().T) / 2))[0])
    if ident is not None:
        a = S[1:, 1:]
        lo = max(lo, ident, float((1 + 7 * np.linalg.eigvalsh((a + a.T) / 2)[0]) / 8))
    used = 0
    for niter, tolerance in [(256, 1e-6), (1024, 1e-4)]:
        if hi - lo < tolerance:
            break
        lower, D = ppt.solve(T, hi, it=niter)
        ppt.check(T, D, x)
        lo = max(lo, float(lower))
        used = niter
    assert lo <= hi + 1e-9
    u = np.kron(x.conj(), x)
    assert abs(np.vdot(u, T @ u) - hi) < 1e-10
    return min(lo, hi), hi, used, x


def measure(i, U, method, sequence):
    theta, K, phi = sequence
    f, L = M.fold(theta, K)
    W = M.circuit(f, L, phi)
    err = M.opnorm(W - U)
    N, s, z = M.rates(f)
    S = M.evolve(f, L, U, s, z)
    ion = (8 + S.trace(axis1=1, axis2=2)) / 72
    atom, exposure, T = M.neutral(U, method, theta, K, phi)
    program, stats = C.prepare(U, theta, K, phi, method)
    assert abs(stats["exposure"] - exposure) < 1.0e-10
    r = M.REF
    prob = np.prod((1 - s[r]) * (1 - z[r]) + s[r] * z[r] / 3) * (1 - err**2 / 2) ** 2
    lo, hi, _, _ = bounds(S[r], prob, i)
    a, b, _, _ = bounds(T, None, i)
    result = dict(
        id=i,
        method=method,
        active=int(np.any(f != 0, axis=1).sum()),
        angle=np.sum(np.abs(f)) / M.A,
        drive=N.sum() / (2 * M.A),
        echo=stats["echo"],
        exposure=exposure,
        op=err,
        ion=ion[r],
        atom=atom[r],
        ion_lo=lo,
        ion_hi=hi,
        atom_lo=a,
        atom_hi=b,
    )
    if i >= 500:
        return result, None, None
    # Keep either scattering or dephasing, with both calibrated at the same p2.
    s[1] = s[r]
    z[1] = 0
    s[2] = 0
    z[2] = z[r]
    v = (64 - M.evolve(f, L, U, s, z).trace(axis1=1, axis2=2)) / 72
    local = C.variant(program)
    zone = C.variant(program, True)
    assert abs(local["avg"] - atom[r]) < 1.0e-11
    budget = dict(
        id=i,
        method=method,
        v0=v[0],
        vs=v[1],
        vz=v[2],
        vsz=v[r],
        base=1 - atom[r],
        relax=1 - atom[M.RELAX],
        dephase=1 - atom[M.DEPHASE],
        with_local=1 - local["avg_local"],
        with_move=1 - local["avg_local_move"],
        k0=atom[M.K0],
        k2=atom[M.K2],
        zone_avg=zone["avg"],
        zone_local=zone["avg_local"],
    )
    return result, dict(ion=ion, neutral=atom[: len(M.P2)]), budget


def structured(worker):
    rows = []
    for i, name, m, c, e in CASES:
        U = targets.target(i)
        raw, _ = targets.rational(i)
        if i == 600:
            role = (1, 0, 2)
            word = worker.run(special.grid(raw, role), 27)["packet"]
        else:
            gate = special.SPECS[i]()
            role = gate.role
            word, _, _ = gate.encode(U, raw)
        resources(word, special.grid(raw, role), c, e)
        circuits = {"czzd": serial.actual(pulses(word), role)}
        if i not in (500, 501):
            circuits["zxz"] = serial.matrix(U, "zxz")
        circuits["qsd"] = serial.matrix(U, "qsd")
        circuits["qiskit"] = serial.fixed(i)
        assert len(circuits["qiskit"][0]) == m
        for method, q in circuits.items():
            result, _, _ = measure(i, U, method, q)
            rows.append(dict(name=name, **result))
        print(name, flush=True)
    return rows


def random_case(worker, i):
    U = targets.target(i)
    raw, radius = targets.rational(i)
    v = worker.run(raw, 27, radius, replay=True)
    lo, hi = error_interval(v["packet"], raw, radius, 27)
    for name in ("czzd", "zxz", "qsd"):
        q = pulses(v["packet"]) if name == "czzd" else serial.matrix(U, name)
        assert len(q[0]) == dict(czzd=8, zxz=19, qsd=20)[name]
        row, curves, budget = measure(i, U, name, q)
        if name == "czzd":
            row["op"] = (lo + hi) / 2
        yield row, curves, budget


def summarize(out, med, data):
    draw = np.random.default_rng(716785).integers(100, size=(10000, 100))

    def summary(x):
        return np.r_[np.median(x), np.median(np.asarray(x)[draw], axis=1)]

    def stats(key, h):
        lo, hi = np.percentile(h[1:], [2.5, 97.5])
        return {key: h[0], key + "_lo95": lo, key + "_hi95": hi}

    # Pair the same 100 targets across both compilers in each resample.
    schedules = []
    for field in ("base", "with_local", "with_move", "zone_avg", "zone_local"):
        f = []
        for method in ("czzd", "zxz"):
            sample = sorted((r["id"], r[field]) for r in data if r["method"] == method)
            assert [i for i, _ in sample] == list(range(100))
            x = np.array([v for _, v in sample])
            f.append(summary(x if field.startswith("zone_") else 1 - x))
        a, b = f
        gain = 1 - (1 - a) / (1 - b)
        schedules.append(dict(schedule=field, czzd=a[0], zxz=b[0], **stats("gain", gain)))
    write(out / "exposure.csv", schedules)

    sens = []
    for ratio in (0, 2):
        medians = {
            key: float(np.median([r["k" + str(ratio)] for r in data if r["method"] == key]))
            for key in ("czzd", "zxz", "qsd")
        }
        sens.append(
            dict(ratio=ratio, **medians, gain=1 - (1 - medians["czzd"]) / (1 - medians["zxz"]))
        )
    write(out / "sensitivity.csv", sens)
    print("Dephasing", sens)
    hdr = {"ion": "three", "neutral": "neutral"}
    for platform, name in hdr.items():
        series = []
        gains = []
        for rate in M.P2[1:]:
            x, y = (
                summary([med[platform, method, i, rate] for i in range(100)])
                for method in ("czzd", "zxz")
            )
            gains.append(dict(p2=rate, **stats("gain", 1 - (1 - x) / (1 - y))))
        write(out / name / "gain.csv", gains)
        for method in ["czzd", "zxz", "qsd"]:
            for rate in M.P2:
                v = summary([med[platform, method, i, rate] for i in range(100)])
                lo, hi = np.percentile(v[1:], [2.5, 97.5])
                series.append(dict(p2=rate, scheme=method, avg=v[0], lo95=lo, hi95=hi))
        write(out / name / "curves.csv", series)
    ion = []
    atom = []
    for method in ["czzd", "zxz", "qsd"]:
        q = [r for r in data if r["method"] == method]
        assert [v["id"] for v in q] == list(range(100))
        get = lambda k: summary([v[k] for v in q])
        v0, vs, vz, vsz = map(get, ["v0", "vs", "vz", "vsz"])
        ions = dict(
            v0=v0,
            vs=vs,
            vz=vz,
            vsz=vsz,
            phase=0.5 * ((vz - v0) + (vsz - vs)),
            scattering=0.5 * ((vs - v0) + (vsz - vz)),
        )
        h, r, z, g, m = map(get, ["base", "relax", "dephase", "with_local", "with_move"])
        decay = (r + h - z - v0) / 2
        atoms = dict(
            phase=h - decay,
            decay=decay,
            local=g - h,
            shuttle=m - g,
            base=h,
            with_local=g,
            with_move=m,
        )
        for fields, rows in ((ions, ion), (atoms, atom)):
            row = dict(scheme=method)
            for k, v in fields.items():
                assert v.min() > -1e-11
                row.update(stats(k, v))
            rows.append(row)
    write(out / "three/ion_breakdown/summary.csv", ion)
    write(out / "neutral/breakdown.csv", atom)


def report_minimum(rows):
    """Table D.4 takes medians before rounding each endpoint outwards."""
    groups = {}
    for row in rows:
        key = row.get("name", "Haar"), row["method"]
        groups.setdefault(key, []).append(row)
    print("Target  Method  Angle  Drive  Echo  Ion minimum (%)  Atom minimum (%)")
    for (name, method), group in groups.items():

        def med(field):
            return np.median([v[field] for v in group])

        def interval(device):
            lo = floor(100000 * med(device + "_lo")) / 1000
            hi = ceil(100000 * med(device + "_hi")) / 1000
            return f"[{lo:.3f}, {hi:.3f}]"

        costs = [f"{med(k):.2f}" for k in ("angle", "drive", "echo")]
        print(name, method, *costs, interval("ion"), interval("atom"))


def haar(worker):
    out = RUNS / "noise"
    rows = []
    data = []
    med = {}
    for i in range(100):
        for r, curves, budget in random_case(worker, i):
            for device, values in curves.items():
                for p, v in zip(M.P2, values):
                    med[device, r["method"], i, p] = v
            rows.append(r)
            data.append(budget)
        if (i + 1) % 10 == 0:
            print(f"{i + 1} Haar targets", flush=True)
    write(out / "haar.csv", rows)
    write(out / "schedules.csv", data)
    summarize(out, med, data)
    report_minimum(rows)
    errors = [r["op"] for r in rows if r["method"] == "czzd"]
    print("Median operator error", np.median(errors))
    for key in ("ion", "atom"):
        lower = [r[key + "_lo"] for r in rows if r["method"] == "czzd"]
        baseline = [r[key] for r in rows if r["method"] == "zxz"]
        print(key, "minimum above serial average:", sum(x > y for x, y in zip(lower, baseline)))


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser()
    cli.add_argument("group", choices=["haar", "special"])
    group = cli.parse_args().group
    M.check_calibration()
    with Engine() as worker:
        if group == "haar":
            haar(worker)
        else:
            records = structured(worker)
            write(RUNS / "noise/special.csv", records)
            report_minimum(records)
