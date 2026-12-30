"""Four-qubit targets and the two outer factorizations in Table D.5."""

import numpy as np
from assemble import I, X, Y, Z, kron, norm
from leaf import leaf
from qiskit.synthesis.unitary.qsd import _block_zxz_decomp
from scipy.linalg import expm, schur


def target(i):
    if i == 12:
        h = sum(
            kron(*[p if k in {j, (j + 1) % 4} else I for k in range(4)])
            for j in range(4)
            for p in (X, Y, Z)
        )
        return expm(-0.2j * h)
    gen = np.random.Generator(np.random.PCG64([8327019, 16, i]))
    a, b = gen.standard_normal((2, 16, 16))
    q, r = np.linalg.qr(a + 1j * b)
    d = np.diag(r)
    u = q * (d / np.abs(d))
    u[:, -1] *= np.exp(-1j * np.angle(np.linalg.det(u)))
    return u


def split(a, b):
    t, V = schur(a @ b.conj().T, output="complex")
    theta = np.angle(np.diag(t)) / 2
    W = np.exp(-1j * theta[:, None]) * (V.conj().T @ a)
    return V, theta, W


def plan(u, opened):
    M, N, B, C = _block_zxz_decomp(u)
    L, a, D = split(M, N)
    E, b, R = split(np.eye(len(u) // 2), C)
    z = np.diag([(-1) ** (j & 3).bit_count() if opened else 1 for j in range(len(u) // 2)])
    F, c, G = split(D @ E, z @ D @ B @ E @ z)
    return np.stack([R, G, F, L]), np.stack([b, c, a])


def generate(i):
    u = target(i)
    b, t = plan(u, True)
    c, w = plan(u, False)
    assert norm(b[0] - c[0]) < 1.0e-12 and norm(b[3] - c[3]) < 1.0e-12
    blocks = list(b) + [c[1], c[2]]
    return dict(target=u, blocks=b, angles=t, gray_blocks=c, gray_angles=w), [
        leaf(x, 42) for x in blocks
    ]
