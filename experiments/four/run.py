"""Four-qubit circuits for Table D.5 and the two independent samples."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from statistics import median

import assemble as m
import baselines
import channels
import controls as atoms
import inputs
import mux
import numpy as np
import special
from common import RUNS, write
from compile8 import Engine
from leaf import input_radius

ROLES = ((0, 1, 2), (1, 0, 2), (2, 0, 1))
RATES = (0.0008, 0.005)
CASES = {"table": range(13), "selection": range(13, 113), "independent": range(113, 369)}


def exposure(th):
    total = 0.0
    for a in th:
        w, t, _ = atoms.schedule(a, 4)
        total += len(w) * sum(z[0] for z in t)
    return total


def remap(leaf, role):
    # Index 0 is the outside qubit. The leaf acts on 1,2,3.
    roles = (0,) + tuple(1 + x for x in role)
    z = np.zeros_like(leaf["theta"])
    for k, (a, b) in enumerate(m.EDGES):
        e = tuple(sorted([roles[a], roles[b]]))
        z[:, m.EDGES.index(e)] = leaf["theta"][:, k]
    return dict(phase=leaf["phase"], theta=z, K=leaf["K"][:, np.argsort(roles)])


def choose(worker, rec, U, inner):
    """Choose by atom-periods before applying either noise model."""
    proposals = []
    for role in ROLES if inner else ROLES[:1]:
        t = special.grid(rec["target"], role)
        input_radius(t, 42)
        result = worker.run(t, 42, replay=True)
        s = m.Schedule()
        s.leaf(dict(target=t, packet=result["packet"], phase=rec["phase"]), special.assign(U, role))
        q = remap(s.export(), role)
        assert len(q["theta"]) == 8 and m.norm(m.replay(**q) - np.kron(m.I, U)) < 1.0e-12
        proposals.append((exposure(q["theta"]), role[0] + 1, q))
    _, first, circuit = min(proposals, key=lambda x: x[0])
    return circuit, first


def append_leaf(s, q):
    s.phase *= q["phase"]
    for j, row in enumerate(q["K"]):
        if j:
            s.add({e: a for e, a in zip(m.EDGES, q["theta"][j - 1]) if a != 0})
        for wire, Q in enumerate(row):
            s.loc(wire, Q)


def compose(leaves, data, gray):
    s = m.Schedule() if gray else mux.Circuit()
    key = "gray_angles" if gray else "angles"
    for j, k in enumerate([0, 4, 5, 3] if gray else [0, 1, 2, 3]):
        append_leaf(s, leaves[k])
        if j == 3:
            break
        if j == 1:
            s.loc(0, m.H)
        if gray:
            s.mux(data[key][j], "closed", True)
        else:
            s.mux(data[key][j], ("right", "closed", "left")[j])
        if j == 1:
            s.loc(0, m.H)
    return s.export()


def designs(worker, i):
    data, recs = inputs.generate(i)
    U = data["target"]
    leaves = []
    first = []
    for j, rec in enumerate(recs):
        v = data["blocks"][j] if j < 4 else data["gray_blocks"][j - 3]
        q, r = choose(worker, rec, v, j in (1, 2, 4, 5))
        leaves.append(q)
        first.append(r)
    circuits = {48: compose(leaves, data, False), 56: compose(leaves, data, True)}
    if i < 12:
        circuits.update({95: baselines.serial(U), 94: baselines.merge94(U), 76: baselines.kak76(U)})
    return U, circuits, {48: first[1:3], 56: first[4:6]}


def trial(i):
    with Engine() as worker:
        U, circuits, roles = designs(worker, i)
    rows = []
    for size, q in circuits.items():
        assert len(q["theta"]) == size
        error = m.norm(m.replay(**q) - U)
        assert error < 1.0e-10
        K = np.stack([m.kron(*layer) for layer in q["K"]])
        program, info = atoms.prepare(U, q["theta"], K, q["phase"], "four")
        record = dict(
            id=i,
            calls=size,
            op=error,
            echo=info["echo"],
            exposure=info["exposure"],
            middle_wires=" ".join(map(str, roles.get(size, []))),
        )
        if i <= 12:
            st, rate, stats = channels.ion_plan(U, q["theta"], K, q["phase"])
            assert abs(stats["echo"] - info["echo"]) < 1.0e-9
            record.update(angle=stats["angle"], drive=stats["drive"])
        for p in RATES:
            row = dict(**record, p2=p, atom=channels.atom(program, p))
            if i <= 12:
                row["ion"] = channels.ion(st, rate, stats, p)
            rows.append(row)
    return rows


def summarize(rows):
    summary = []
    for n in (48, 56):
        error = max(r["op"] for r in rows if r["calls"] == n)
        print(n, "calls, maximum operator error", error)
    for p in RATES:
        for n in (95, 94, 76, 56, 48):
            data = [r for r in rows if r["p2"] == p and r["calls"] == n and r["id"] != 12]
            if not data:
                continue
            cols = ("angle", "drive", "echo", "exposure", "atom", "ion")
            entry = dict(calls=n, p2=p)
            for key in cols:
                if key not in data[0]:
                    continue
                entry[key] = median(r[key] for r in data)
            summary.append(entry)
        for metric in ("atom", "ion"):
            if metric not in rows[0]:
                continue
            best = {}
            for r in rows:
                if r["id"] == 12 or r["p2"] != p:
                    continue
                best.setdefault(r["id"], {})[r["calls"]] = r[metric]
            wins = sum(q[48] > max(v for k, v in q.items() if k != 48) for q in best.values())
            print(metric, p, "48 calls ranked first", wins, "of", len(best))
    return summary


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("group", choices=tuple(CASES))
    cli.add_argument("--jobs", type=int, default=1)
    opts = cli.parse_args()
    rows = []
    with ProcessPoolExecutor(opts.jobs) as pool:
        for result in pool.map(trial, CASES[opts.group]):
            rows.extend(result)
            print("Target", result[0]["id"], flush=True)
    out = RUNS / "four"
    write(out / (opts.group + ".csv"), rows)
    write(out / (opts.group + "_medians.csv"), summarize(rows))
