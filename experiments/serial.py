"""Serial syntheses. Matrix bit zero corresponds to the last wire."""

import models as M
import numpy as np
import special
import targets
from qiskit import QuantumCircuit, transpile
from qiskit.circuit.library import HamiltonianGate, QFTGate
from qiskit.quantum_info import Operator
from qiskit.synthesis import qs_decomposition, two_qubit_cnot_decompose
from qiskit.synthesis.unitary.qsd import two_qubit_decompose_up_to_diagonal
from scipy.linalg import cossin, expm, schur

EDGES = ((0, 1), (0, 2), (1, 2))
I = np.eye(2, dtype=complex)
H = np.array([[1, 1], [1, -1]], complex) / np.sqrt(2.0)
Z = np.array([1.0, -1.0])
ZSTEP = np.diag(np.exp(-1j * (np.pi / 4) * Z))
GRAY = (0, 1, 3, 2)
WALSH = np.array([[(-1) ** ((b & g).bit_count()) for b in range(4)] for g in GRAY]) / 4.0


def demux(u, v):
    """diag(u,v) = (I x a) UCRz(r) (I x b), Qiskit angles."""
    t, a = schur(u @ v.conj().T, output="complex")
    r = -np.angle(np.diag(t))
    b = np.exp(-0.5j * r[:, None]) * (a.conj().T @ v)
    return a, r, b


def conventional_qsd(u):
    """Shende-Bullock-Markov CSD QSD for 8x8 with both optimizations."""
    (p, q), ang, (r, s) = cossin(u, p=4, q=4, separate=True)
    # The closing CZ on control 1 in the Gray Ry anticommutes with Y
    # on its active sector and can be absorbed in the lower output block.
    a, z_out, b = demux(p, q @ np.diag([1.0, 1.0, -1.0, -1.0]))
    c, z_in, d = demux(r, s)
    qc = QuantumCircuit(3)
    # Each diagonal commutes with the next controlled rotation.
    carry = np.eye(4, dtype=complex)
    for block, kind, theta in ((d, "z", z_in), (c, "y", 2 * ang), (b, "z", z_out)):
        carry, new = two_qubit_decompose_up_to_diagonal(block @ carry)
        qc.compose(QuantumCircuit._from_circuit_data(new), [0, 1], inplace=True)
        for j, x in enumerate(WALSH @ theta):
            if kind == "z":
                qc.rz(x, 2)
                qc.cx(j % 2, 2)
            else:
                qc.ry(x, 2)
                if j < 3:
                    qc.cz(j % 2, 2)
    qc.compose(two_qubit_cnot_decompose(a @ carry), [0, 1], inplace=True)
    return qc


def emit(qc):
    """Chronological local layers and one +pi/4 ZZ per CZ-equivalent."""
    phase = np.exp(1j * float(qc.global_phase))
    local = []
    theta = []
    wires = [I] * 3

    def flush():
        nonlocal phase, wires
        for i, v in enumerate(wires):
            # retain global phase while placing the local matrices in SU(2)
            f = np.exp(0.5j * np.angle(np.linalg.det(v)))
            phase *= f
            wires[i] = v / f
        local.append(np.kron(wires[0], np.kron(wires[1], wires[2])))
        wires = [I] * 3

    for g in qc.data:
        ix = [2 - qc.find_bit(w).index for w in g.qubits]
        if len(ix) == 1:
            k = ix[0]
            wires[k] = g.operation.to_matrix() @ wires[k]
            continue
        name = g.operation.name
        if name not in ("cx", "cz"):
            raise RuntimeError(name)
        a, b = ix
        if name == "cx":
            wires[b] = H @ wires[b]
        # CZ = exp(i*pi/4) exp(-i*pi*(Za+Zb)/4) exp(i*pi*ZaZb/4).
        wires[a] = ZSTEP @ wires[a]
        wires[b] = ZSTEP @ wires[b]
        phase *= np.exp(0.25j * np.pi)
        flush()
        theta.append(np.eye(3)[EDGES.index(tuple(sorted(ix)))] * (0.25 * np.pi))
        if name == "cx":
            wires[b] = H
    flush()
    return np.array(theta).reshape(-1, 3), np.array(local), phase


def circuit(i):
    qc = QuantumCircuit(3)
    if i == 500:
        qc.ccx(2, 1, 0)
    if i == 501:
        qc.cswap(2, 1, 0)
    if i == 502:
        qc.append(QFTGate(3), range(3))
    if i == 503:
        mat = expm(-0.2j * sum(np.kron(p, p) for p in M.P[1:]))
        qc.unitary(mat, [1, 2])
        qc.unitary(mat, [0, 1])
    overlap = np.vdot(Operator(qc).data, targets.target(i)) / 8
    assert abs(1 - abs(overlap)) < 1e-10
    qc.global_phase += np.angle(overlap)
    assert M.opnorm(Operator(qc).data - targets.target(i)) < 1e-12
    return qc


def actual(pulses3, role):
    t, l, ph = pulses3
    # Relabel both input and output with exactly the same permutation.
    # Return the pulse list on the original wires for all fidelity calculations.
    idx = np.argsort(special.img(role))
    th = np.zeros_like(t)
    for col, (a, b) in enumerate(M.EDGES):
        th[:, M.EDGES.index(tuple(sorted((role[a], role[b]))))] = t[:, col]
    return th, l[:, idx, :][:, :, idx], ph


def fixed(i):
    """Transpile the supplied circuit and restore the requested output order."""
    U = targets.target(i)
    role = (0, 1, 2)
    if i == 600:
        role = (1, 0, 2)
        U = special.assign(U, role)
        h = special.assign(targets.Hmat(), role)
        qc = QuantumCircuit(3)
        qc.append(HamiltonianGate(h, 0.2), range(3))
    else:
        qc = circuit(i)
    assert M.opnorm(Operator(qc).data - U) < 1.0e-12
    q = transpile(qc, basis_gates=["u", "cx"], optimization_level=3, seed_transpiler=8327019)
    if q.layout is not None:
        assert i == 502 and q.layout.final_index_layout() == [2, 1, 0]
        assert M.opnorm(Operator.from_circuit(q).data - U) < 1.0e-12
        # Keep the swap as three CNOTs without another pass through the optimizer.
        q.cx(0, 2)
        q.cx(2, 0)
        q.cx(0, 2)
    assert M.opnorm(Operator(q).data - U) < 1.0e-10
    return actual(emit(q), role)


def matrix(u, method):
    if method == "zxz":
        qc = qs_decomposition(u)
    elif method == "qsd":
        qc = conventional_qsd(u)
    else:
        raise ValueError(method)
    assert M.opnorm(Operator(qc).data - u) < 1.0e-10
    return emit(qc)
