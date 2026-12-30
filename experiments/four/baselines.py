"""Serial Block-ZXZ, the last-boundary merge, and Cartan leaves."""

import numpy as np
from assemble import H, I, Schedule, X, Y, Z, kron, norm, replay
from inputs import plan
from qiskit.quantum_info import Operator
from qiskit.synthesis import TwoQubitWeylDecomposition, qs_decomposition
from scipy.linalg import polar

YY = kron(Y, Y)
ZZ = kron(Z, Z)
RYX = (I + 1j * X) / np.sqrt(2)


def split_at_boundary(A, after):
    """A = RZZ(t)W' for after=True; A = W'RZZ(t) otherwise."""
    A = polar(A)[0]
    phase = np.exp(0.25j * np.angle(np.linalg.det(A)))
    W = A / phase
    sharp = YY @ W.T @ YY
    B = W @ sharp if after else sharp @ W
    t = 0.5 * np.arctan2(np.trace(B).imag, np.trace(ZZ @ B).real)
    R = np.diag(np.exp(-1j * t * np.diag(ZZ)))
    D = TwoQubitWeylDecomposition(R @ W if after else W @ R, fidelity=None)
    assert abs(D.c) < 1.0e-10, (D.a, D.b, D.c)
    S = Schedule()
    S.phase = phase * np.exp(1j * D.global_phase)
    S.loc(2, D.K2l)
    S.loc(3, D.K2r)
    for angle, F in [(D.a, H), (D.b, RYX)]:
        for k in [2, 3]:
            S.loc(k, F.conj().T)
        S.add({(2, 3): angle})
        for k in [2, 3]:
            S.loc(k, F)
    S.loc(2, D.K1l)
    S.loc(3, D.K1r)
    W0 = replay(**S.export())[:4, :4]
    assert norm((R.conj().T @ W0 if after else W0 @ R.conj().T) - A) < 1e-10
    return S, t


def append(s, u):
    s.phase *= u.phase
    s.K[-1] = u.K[0] @ s.K[-1]
    s.K.extend(u.K[1:])
    s.theta.extend(u.theta)


def short_mux(ang, side, in_edge=0.0, out_edge=0.0):
    s = Schedule()
    s.mux(ang, side)
    for i, t in [(0, in_edge), (-1, out_edge)]:
        assert s.theta[i][-1] == 0
        s.theta[i][-1] = t
    return s


def three(U):
    blocks, ang = plan(polar(U)[0], True)
    (r, tr), (g, tg), (f, tf), (l, tl) = [split_at_boundary(W, j < 2) for j, W in enumerate(blocks)]
    s = Schedule()
    append(s, r)
    append(s, short_mux(ang[0], "right", in_edge=tr))
    s.loc(1, H)
    append(s, g)
    append(s, short_mux(ang[1], "closed", in_edge=tg, out_edge=tf))
    append(s, f)
    s.loc(1, H)
    append(s, short_mux(ang[2], "left", out_edge=tl))
    append(s, l)
    assert len(s.theta) == 15
    err = norm(replay(**s.export()) - kron(I, U))
    assert err < 1e-10, err
    return s


def kak76(U):
    s = Schedule()
    blocks, ang = plan(U, True)
    for i, A in enumerate(blocks):
        append(s, three(A))
        if i == 3:
            break
        if i == 1:
            s.loc(0, H)
        s.mux(ang[i], ("right", "closed", "left")[i])
        if i == 1:
            s.loc(0, H)
    return s.export()


def merge94(U):
    qc = qs_decomposition(U)
    ops = [([3 - qc.find_bit(w).index for w in g.qubits], g.operation) for g in qc.data]
    # The last full two-wire synthesis follows a controlled flip onto wire 1.
    n = [j for j, (ix, _) in enumerate(ops) if len(ix) > 1][-4]
    assert ops[n][0][1] == 1 and ops[n][0][0] in (2, 3)
    s = Schedule()
    s.phase = np.exp(1j * float(qc.global_phase))
    for ix, g in ops[: n + 1]:
        if len(ix) == 1:
            s.loc(ix[0], g.to_matrix())
        else:
            assert g.name == "cx"
            s.flips(ix[1], [ix[0]])
    v = Schedule()
    for ix, g in ops[n + 1 :]:
        if len(ix) == 1:
            if ix[0] < 2:
                s.loc(ix[0], g.to_matrix())
            else:
                v.loc(ix[0], g.to_matrix())
        else:
            assert set(ix) == {2, 3} and g.name == "cx"
            v.flips(ix[1], [ix[0]])
    W = replay(**v.export())[:4, :4]
    u, t = split_at_boundary(W, False)
    assert s.theta[-1][-1] == 0
    s.theta[-1][-1] = t
    append(s, u)
    out = s.export()
    assert norm(replay(**out) - Operator(qc).data) < 1e-10
    return out


def serial(U):
    s = Schedule()
    qc = qs_decomposition(U)
    s.phase = np.exp(1j * float(qc.global_phase))
    for g in qc.data:
        ix = [3 - qc.find_bit(w).index for w in g.qubits]
        if len(ix) == 1:
            s.loc(ix[0], g.operation.to_matrix())
        else:
            assert g.operation.name == "cx"
            s.flips(ix[1], [ix[0]])
    packet = s.export()
    assert norm(replay(**packet) - Operator(qc).data) < 1e-12
    return packet
