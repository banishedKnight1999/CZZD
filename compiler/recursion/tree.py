"""CSD recursion with four children and three Walsh rotations at each split."""

import math
import os
from pathlib import Path

for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
import phase
from masks import calls, cb, path, verify
from scipy.linalg import cossin, schur

base = Path(__file__).resolve().parents[1]

from rational import exact_columns, rounded

PHASE_BITS = 48


def fwht(v):
    # Unnormalized Walsh transform down the first index, with Python
    # integers or a signed integer dtype with adequate range.
    v = v.copy()
    d = 1
    while d < len(v):
        t = v.reshape((-1, 2, d) + v.shape[1:])
        a = t[:, 0].copy()
        t[:, 0] = a + t[:, 1]
        t[:, 1] = a - t[:, 1]
        d *= 2
    return v


def split_branches(A, B):
    D, V = schur(A @ B.conj().T, output="complex")
    angles = np.angle(np.diag(D)) / 2
    W = np.exp(1j * angles[:, None]) * (V.conj().T @ B)
    return V, angles, W


def separate(U, opened, deferred=False):
    d = len(U) // 2
    (A0, A1), th, (C0, C1) = cossin(U, p=d, q=d, separate=True)
    v0, left, wl = split_branches(A0, 1j * A1)
    vr, right, v3 = split_branches(C0, -1j * C1)
    if opened:
        mask = path(d.bit_length() - 1)[-1][0]
        sig = np.array([(-1) ** (mask & j).bit_count() for j in range(d)])
        b0 = (wl * np.exp(-1j * th)) @ vr
        b1 = (wl * np.exp(1j * th)) @ vr
        v1, middle, v2 = split_branches(b0, sig[:, None] * b1 * sig[None, :])
    else:
        v1, middle, v2 = wl, -th, vr
    g = [v0, v1, v2, v3]
    if deferred:
        return g, (left, middle, right)
    # Choose phases that make the four children special unitary.
    determinants = [np.linalg.slogdet(x)[0] for x in g]
    if math.prod(determinants).real < 0:
        middle[0] += np.pi
        v2[0] *= -1
        determinants[2] *= -1
    assert abs(math.prod(determinants) - 1) < 1e-8
    phases = [np.exp(-1j * np.angle(z) / d) for z in determinants[:3]]
    phases.append(np.conj(math.prod(phases)))
    gs = [x * p for x, p in zip(g, phases)]
    return gs, (left, middle, right)


def coefficients(f):
    m = np.rint(f * (2**PHASE_BITS / np.pi)).astype(np.int64)
    a = fwht(m)
    assert np.array_equal(fwht(a), len(m) * m)
    return a.tolist()


class Synthesis:
    def __init__(self, engine, precision, deferred=False):
        self.deferred = deferred
        self.angles = []
        self.engine = engine
        self.p = precision
        self.leaves = 0
        self.count = 0

    def build(self, U):
        if len(U) == 8:
            if self.deferred:
                # All upper matrices live in U(d). Only the 8 x 8 leaves
                # require a scalar choice. Restore their product on the wires.
                tilt = np.angle(np.linalg.slogdet(U)[0]) / 8
                self.angles.append(tilt)
                U = U * np.exp(-1j * tilt)
            raw = np.stack((U.real, U.imag))
            cols, norms = exact_columns(raw)
            # A rational representation of a proved special unitary. The
            # difference from the original large target is checked on the
            # fully recomposed matrix, with the actual emitted phase grids.
            arg, radius = rounded(cols, norms, self.p + 64, self.p + 140)
            v = self.engine.run(arg, self.p, radius)
            self.leaves += 1
            self.count += 8

            return v["packet"]
        b = len(U).bit_length() - 2
        opened = b <= 5
        gs, ang = separate(U, opened, self.deferred)

        self.count += 3 * cb(b) - 2 * int(opened)
        return dict(walsh=[coefficients(a) for a in ang], children=[self.build(v) for v in gs])


def synthesize(U, p, engine):
    """Build the tree. Verify against the original target before using it."""
    if not __debug__:
        raise RuntimeError("enable assertions")
    n = len(U).bit_length() - 1
    if U.shape != (1 << n, 1 << n) or not 4 <= n <= 10:
        raise ValueError("matrix dimension")
    for b in range(3, n):
        verify(b)
    worker = Synthesis(engine, p, n >= 9)
    circuit = worker.build(U)
    if worker.deferred:
        position = math.fsum(worker.angles) * (1 << n) / math.tau
        if abs(position - round(position)) > 1e-4:
            raise ArithmeticError("ambiguous central phase")
        j = round(position) % (1 << n)
        circuit["central_exponent"] = j
        circuit["correction"] = phase.program(n, j)
        assert sum(row[0] == "zz" for row in circuit["correction"]) == phase.extra(n)

    assert worker.count == calls(n) and worker.leaves == 4 ** (n - 3)
    assert worker.count + phase.extra(n) <= 4 ** (n - 1) - 2**n
    return dict(n=n, p=p, phase_bits=PHASE_BITS, tree=circuit)
