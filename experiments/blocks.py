"""Compile three-wire blocks of a unitary circuit and count entangling steps."""

import argparse
import json
import math
from fractions import Fraction as F
from pathlib import Path

import checker
import mpmath as mp
import numpy as np
import wire
from common import RUNS, write
from compile8 import Engine
from qiskit import QuantumCircuit, qasm2, transpile
from qiskit.quantum_info import Operator


def budget(m, eps):
    if not 0 < eps < 1 or m < 0:
        raise ValueError("expected 0 < epsilon < 1 and M >= 0")
    if not m:
        return 0
    n = (m * eps.denominator + eps.numerator - 1) // eps.numerator
    return (n - 1).bit_length()


def count_depth(n, schedule):
    busy = [0] * n
    count = 0
    for group in schedule:
        if len(group) < 2:
            continue
        end = 1 + max(busy[q] for q in group)
        for q in group:
            busy[q] = end
        count += 1
    return dict(count=count, depth=max(busy, default=0))


def gates(qc):
    for step in qc.data:
        if step.operation.name != "barrier":
            yield step.operation, [qc.find_bit(q).index for q in step.qubits]


def stats(qc):
    return count_depth(qc.num_qubits, [q for _, q in gates(qc)])


def split(qc):
    block = []
    used = set()
    for op, w in gates(qc):
        if len(used.union(w)) > 3:
            yield block
            block = []
            used = set()
        block.append((op, w))
        used.update(w)
    if block:
        yield block


def selected(block):
    return len({i for _, w in block for i in w}) == 3 and sum(len(w) == 2 for _, w in block) >= 8


def rational_block(block, p):
    """Enclose the product of the given U and CX gates, retaining its scalar phase."""
    iv = mp.iv
    previous = iv.prec
    try:
        iv.prec = p + 192
        with mp.workprec(p + 192):
            phase = F(0)
            mat = [[iv.mpc(int(i == j)) for j in range(8)] for i in range(8)]
            for op, w in block:
                if op.name == "cx":
                    c, t = w
                    mat = [mat[x ^ (((x >> c) & 1) << t)] for x in range(8)]
                    continue
                if op.name != "u":
                    raise ValueError(op.name)
                # Factoring out exp(i(phi+lambda)/2) gives a determinant-one gate.
                theta, phi, lam = map(float, op.params)
                phase += (F(phi) + F(lam)) / 2
                theta, phi, lam = map(iv.mpf, (theta, phi, lam))
                s, c = iv.sin(theta / 2), iv.cos(theta / 2)

                def expi(a):
                    return iv.mpc(iv.cos(a), iv.sin(a))

                A = c * expi(-(phi + lam) / 2)
                B = -s * expi((lam - phi) / 2)
                C = s * expi((phi - lam) / 2)
                Dgate = c * expi((phi + lam) / 2)
                bit = 1 << w[0]
                for x in range(8):
                    if x & bit:
                        continue
                    a, b = mat[x], mat[x + bit]
                    mat[x] = [A * u + B * v for u, v in zip(a, b)]
                    mat[x + bit] = [C * u + Dgate * v for u, v in zip(a, b)]
            D = 1 << (p + 100)

            def integer(v):
                y = v * D
                n = int(mp.nint(mp.mpf(y.mid)))
                if not abs(y - n) < 1:
                    raise ArithmeticError("insufficient input precision")
                return n

            # Each component is within 1/D. The Frobenius radius is at most 12/D.
            R = dict(
                denominator=D,
                real_numerators=[[integer(x.real) for x in row] for row in mat],
                imag_numerators=[[integer(x.imag) for x in row] for row in mat],
            )
            return R, phase
    finally:
        iv.prec = previous


def synthesize(qc, eps, worker):
    blocks = list(split(qc))
    m = sum(map(selected, blocks))
    p = budget(m, eps)
    cache = {}
    packets = []
    steps = []
    calls = []
    bound = F()
    out = QuantumCircuit(qc.num_qubits)
    out.global_phase = qc.global_phase
    for block in blocks:
        if not selected(block):
            for op, w in block:
                out.append(op, w)
                calls.append(w)
                steps.append(dict(gate=op.name, params=list(map(float, op.params)), wires=w))
            continue
        wires = sorted({i for _, w in block for i in w})
        local = [(op, [wires.index(i) for i in w]) for op, w in block]
        key = tuple((op.name, tuple(op.params), tuple(w)) for op, w in local)
        if key not in cache:
            R, angle = rational_block(local, p)
            result = worker.run(R, p, F(12, R["denominator"]), replay=True)
            cols, d = checker.reconstruct(checker.decode(wire.decode(result["packet"])))
            W = np.array([[complex(x / d, y / d) for x, y in row] for row in zip(*cols)])
            cache[key] = len(packets), W, angle
            packets.append(
                dict(word=result["packet"], phase_radians=str(angle), bound=result["bound"])
            )
        idx, W, angle = cache[key]
        bound += F(packets[idx]["bound"])
        calls.extend([wires] * 8)
        steps.append(dict(word=idx, wires=wires))
        out.unitary(W, wires)
        out.global_phase += float(angle)
    assert bound < F(263 * m, 1000 << p) if m else bound == 0
    return dict(
        M=m,
        p=p,
        bound=str(bound),
        phase_radians=str(F(float(qc.global_phase))),
        packets=packets,
        steps=steps,
        CZZD=count_depth(qc.num_qubits, calls),
    ), out


def table(eps):
    counts = {
        "Grover search": 8,
        "Phase estimation": 5,
        "Fredkin routing": 10,
        "Ripple-carry adder": 3,
        "Triangular-lattice spin simulation": 12,
        "Quantum volume": 15,
    }
    rows = []
    for name, m in counts.items():
        p = budget(m, eps)
        cap = F(263 * m, 1000 << p)
        rows.append(dict(circuit=name, M=m, p=p, upper_bound=math.ceil(cap * 10**12) / 10**12))
    write(RUNS / "blocks/bounds.csv", rows)
    for row in rows:
        print(*row.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="OpenQASM 2 unitary circuit")
    parser.add_argument("--epsilon", type=F, default=F(1, 10**8))
    parser.add_argument("--bqskit", action="store_true")
    opts = parser.parse_args()
    if not opts.input:
        table(opts.epsilon)
        return
    src = qasm2.load(opts.input, custom_instructions=qasm2.LEGACY_CUSTOM_INSTRUCTIONS)
    if src.parameters or any(
        s.clbits or s.operation.name in ("measure", "reset", "initialize", "delay", "store")
        for s in src.data
    ):
        parser.error("supply a unitary circuit with numeric angles")

    def basis(level):
        return transpile(
            src, basis_gates=["u", "cx"], optimization_level=level, seed_transpiler=8507
        )

    fixed = basis(0)
    with Engine() as worker:
        report, out = synthesize(fixed, opts.epsilon, worker)
    controls = {"Qiskit": basis(3)}
    if opts.bqskit:
        import bqskit
        from bqskit.ext import bqskit_to_qiskit, qiskit_to_bqskit

        other = bqskit.compile(
            qiskit_to_bqskit(fixed),
            optimization_level=1,
            max_synthesis_size=3,
            synthesis_epsilon=float(opts.epsilon),
            seed=8507,
            num_workers=1,
        )
        controls["BQSKit"] = bqskit_to_qiskit(other)
    report.update(qubits=fixed.num_qubits, epsilon=str(opts.epsilon))
    for name, circuit in controls.items():
        report[name] = stats(circuit)
    if src.num_qubits <= 8:
        reference = Operator(src).data
        report["numerical_errors"] = {}
        for k, v in dict(controls, CZZD=out).items():
            actual = Operator(v).data
            phase = np.exp(1j * np.angle(np.vdot(actual, reference)))
            report["numerical_errors"][k] = dict(
                raw=float(np.linalg.norm(reference - actual, 2)),
                aligned=float(np.linalg.norm(reference - phase * actual, 2)),
            )
    dest = RUNS / "blocks"
    dest.mkdir(parents=True, exist_ok=True)
    (dest / (opts.input.stem + ".json")).write_text(json.dumps(report, indent=2) + "\n")
    print({k: v for k, v in report.items() if k not in ("steps", "packets")})


if __name__ == "__main__":
    main()
