"""Ion and atom channels on the four-qubit matrix units."""

import itertools
import math
from functools import lru_cache, reduce

import numpy as np
from controls import gamma, masks

A = np.pi / 4
sigmas = np.array(
    [[[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]], complex
)
tensor = lambda mats: reduce(np.kron, mats)


@lru_cache(None)
def signs(n):
    wires = np.array(list(itertools.product([1, -1], repeat=n)))
    edges = np.array(list(itertools.combinations(range(n), 2)))
    return wires[:, edges[:, 0]] * wires[:, edges[:, 1]], edges.T


def calibrate(p):
    # Solve 1-2 lambda + 4 lambda^2/3 = sqrt(1 - 5p/4)
    e = 1.25 * p / (1 + math.sqrt(1 - 1.25 * p))
    lam = e / (1 + math.sqrt(1 - 4 * e / 3))
    assert abs(0.8 * (1 - (1 - 2 * lam + 4 * lam**2 / 3) ** 2) - p) < 1.0e-14
    return lam


def ion_plan(U, theta, K, phase):
    d = len(U)
    n = d.bit_length() - 1
    pair, (i, j) = signs(n)
    assert U.shape == (d, d) and theta.shape == (len(K) - 1, len(i))
    assert np.max(abs(U @ U.conj().T - np.eye(d))) < 1.0e-10
    assert np.max(abs(K @ K.conj().transpose(0, 2, 1) - np.eye(d))) < 1.0e-10
    steps = np.array(K, dtype=complex, copy=True)
    steps[1:] *= np.exp(1j * theta @ pair.T)[:, None, :]
    W = phase * reduce(np.matmul, steps[::-1])
    err = float(np.linalg.norm(W - U, 2))
    if err > 1e-7:
        raise ValueError(("wrong ideal circuit", err))
    steps[-1] = phase * U.conj().T @ steps[-1]
    # Keep full original angles in the unitaries. Folding into the following
    # locals leaves their product with the preceding diagonal unchanged.
    angles = np.abs(theta - 2 * A * np.rint(theta / (2 * A)))
    M = np.zeros((len(theta), n, n))
    M[:, i, j] = M[:, j, i] = angles / 2
    inc = M.sum(axis=1)
    assert ((inc > 0).sum(axis=1) <= 3).all(), "gate uses more than three wires"
    nuc = np.linalg.svd(M, compute_uv=False).sum(axis=1)
    q = inc * (nuc / np.where(inc.sum(axis=1) == 0, 1, inc.sum(axis=1)))[:, None]
    # Min total positive echo time in units a/J. This is separate from ion noise.
    echo = 0.0
    for t, f in zip(theta, angles):
        active = f > 0
        vals = sorted(list(f[active]) + [0.0] * (3 - int(active.sum())))
        u, v, w = vals
        sign = np.prod((t - 2 * A * np.rint(t / (2 * A)))[active])
        echo += (w + v - u if sign >= 0 else v + min(w + u, 2 * A - w - u)) / A
    return (
        steps,
        q,
        dict(
            layers=len(theta),
            ideal_op=err,
            angle=float(angles.sum() / A),
            drive=float(nuc.sum() / (2 * A)),
            echo=float(echo),
            active=int((q > 0).sum()),
        ),
    )


@lru_cache(None)
def indices(n):
    # Each row of an E_ij image is located by a pair of output bit strings.
    d = 1 << n
    r, c = np.divmod(np.arange(d * d), d)
    result = []
    for bit in (2**k for k in reversed(range(n))):
        same = np.flatnonzero(((r ^ c) & bit) == 0)
        flip = ((r[same] ^ bit) * d) + (c[same] ^ bit)
        diff = np.flatnonzero(((r ^ c) & bit) != 0)
        result.append((same, flip, diff))
    return result


def rates(q, p):
    z = calibrate(p)
    scat = 2 * z * q / (2 * z * q + A * (1 - z))
    phase = z * (q > 0)
    pI = np.prod((1 - scat) * (1 - phase) + scat * phase / 3)
    return scat, phase, pI


def ion(steps, q, stats, p):
    """Trace the superoperator by propagating all d^2 matrix units in a batch."""
    d = len(steps[0])
    n = d.bit_length() - 1
    scatter, z, pI = rates(q, p)
    S = np.eye(d * d, dtype=complex).reshape(-1, d, d)
    S = steps[0] @ S @ steps[0].conj().T
    for L, s, ph in zip(steps[1:], scatter, z):
        B = S.reshape(d * d, d * d)
        for alpha, beta, (same, flip, diff) in zip(s, ph, indices(n)):
            if alpha == beta == 0:
                continue
            # Diagonal blocks mix with probability 2s/3. Off-diagonal blocks
            # acquire the factors of the isotropic and phase-flip channels.
            B[:, same] = (1 - 2 * alpha / 3) * B[:, same] + (2 * alpha / 3) * B[:, flip]
            B[:, diff] *= (1 - 4 * alpha / 3) * (1 - 2 * beta)
        S = L @ B.reshape(-1, d, d) @ L.conj().T
    avg0 = np.trace(S.reshape(d * d, d * d)) / (d * d)
    assert abs(avg0.imag) < 2e-10
    tp = np.max(abs(S.trace(axis1=1, axis2=2).reshape(d, d) - np.eye(d)))
    unital = np.max(abs(S[:: d + 1].sum(axis=0) - np.eye(d)))
    assert max(tp, unital) < 2.0e-10
    Fe = float(avg0.real)
    avg = (1 + d * Fe) / (d + 1)
    lower = (1 + d * pI * (1 - stats["ideal_op"] ** 2 / 2) ** 2) / (d + 1)
    assert lower <= avg + 2e-10 and avg <= 1 + 2e-10
    return avg


def atom(program, p, k=0.5):
    n, K, steps, U = program
    d = 2**n
    _, blocks = masks(n)
    g = gamma(p, k)
    g1 = g
    gphi = g * k
    # Row j carries the flattened output of matrix unit j.
    S = np.eye(d * d, dtype=complex).reshape(d * d, d, d)
    S = K @ S @ K.conj().T
    for _, active, seg, L in steps:
        B = S.reshape(d * d, d * d)
        for dt, X, phase in seg:
            S *= phase[:, None] * phase.conj()[None, :]
            damping = math.exp(-dt * g1)
            coherence = math.exp(-dt * (0.5 * g1 + gphi))
            for wire in active:
                gg, ee, off = blocks[wire]
                if X == wire:
                    gg, ee = ee, gg
                if damping != 1.0:
                    B[:, gg] += (1 - damping) * B[:, ee]
                    B[:, ee] *= damping
                B[:, off] *= coherence
        S = L @ S @ L.conj().T
    S = U.conj().T @ S @ U
    tr = S.trace(axis1=1, axis2=2).reshape(d, d)
    assert np.max(abs(tr - np.eye(d))) < 5e-11
    R = S.reshape(d * d, d * d)
    f = (d + R.trace()) / (d * (d + 1))
    assert abs(f.imag) < 5e-13 and f.real <= 1 + 5e-12
    return float(f.real)
