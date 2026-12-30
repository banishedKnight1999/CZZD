"""Numerical comparison for Figure 4(b). Uses SciPy 1.15.3 L-BFGS-B, driven via setulb to avoid wrapper overhead."""

import ctypes
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import _lbfgsb as lb

here = Path(__file__).resolve().parent

dll = ctypes.CDLL(str(here.parents[1] / "build/eval.so"))
cost = dll.cost
cost.restype = ctypes.c_double
cost.argtypes = [ctypes.c_void_p] * 4
SEED = 96472231
S3 = [0, 21, 34, 39]
S2 = [*range(5, 21, 2), *range(24, 34, 2)]


def start(idx, r):
    rng = np.random.default_rng(np.random.SeedSequence([SEED, idx, r]))
    z = rng.uniform(-np.pi, np.pi, 63)
    z[S3] = np.arcsin(np.sqrt(rng.random(4)))
    z[S2] = np.arccos(rng.uniform(-1, 1, len(S2)))
    return z


def python_ref(z):
    i = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    y = 1j * np.array([[0, -1], [1, 0]])
    s = np.diag([1, -1])

    def q(k, n):
        a, b, c = z[k : k + 3]
        u, v = np.cos(a), np.sin(a)
        if n == 3:
            return u * (np.cos(b) * i + 1j * np.sin(b) * s) + 1j * v * (
                np.cos(c) * x + np.sin(c) * y
            )
        if n == 2:
            return u * i + 1j * v * (np.cos(b) * x + np.sin(b) * y)
        return u * i + 1j * v * (s if k == 3 else y)

    w = np.eye(8)
    h = 42
    for j in range(9):
        if j > 0:
            # Physical circuit before absorbing the fixed phase.
            a = 0 if j == 7 else (np.pi / 4 if j == 6 else z[h])
            h += j not in (6, 7)
            b = 0 if j == 3 else z[h]
            h += j != 3
            c = z[h]
            h += 1
            zz = np.kron(s, s)
            w = (
                np.exp(
                    1j
                    * np.diag(
                        a * np.kron(zz, i) + b * np.kron(s, np.kron(i, s)) + c * np.kron(i, zz)
                    )
                )[:, None]
                * w
            )
        u = (
            q(0, 3)
            if not j
            else (i - 1j * x - 1j * y + 1j * s) / 2
            if j in (3, 5)
            else q(4, 1) @ q(3, 1) @ np.diag(np.exp([-1j * np.pi / 4, 1j * np.pi / 4]))
            if j == 8
            else i
        )
        l = q(5 + 2 * j, 3 if j == 8 else 2)
        r = q([24, 26, 28, 30, 32, 34, 37, 38, 39][j], 2 if j < 5 else 3 if j in (5, 8) else 1)
        w = np.kron(u, np.kron(l, r)) @ w
    assert h == 63
    return w


def solve(z, t, cap, m=15):
    begin = time.perf_counter()
    t = np.ascontiguousarray(t, dtype=complex)
    x = np.array(z, copy=True, dtype=float)
    g = np.zeros(63)
    mat = np.empty_like(t)
    ptr = (x.ctypes.data, t.ctypes.data, g.ctypes.data, mat.ctypes.data)
    n = 63
    lo = np.zeros(n)
    hi = np.zeros(n)
    nbd = np.zeros(n, np.int32)
    wa = np.zeros(2 * m * n + 5 * n + 11 * m * m + 8 * m)
    iw = np.zeros(3 * n, np.int32)
    state = np.zeros(2, np.int32)
    ls = np.zeros(4, np.int32)
    ii = np.zeros(44, np.int32)
    ds = np.zeros(29)
    lt = np.zeros(2, np.int32)
    args = (g, 0.0, 1e-13, wa, iw, state, ls, ii, ds, 30, lt)
    # ftol=0, gtol=1e-13. Periodic angles have no artificial bounds.
    count = nev = 0
    f = 0.0
    while True:
        lb.setulb(m, x, lo, hi, nbd, f, *args)
        flag = int(state[0])
        if flag == 3:
            f = cost(*ptr)
            nev += 1
        elif flag == 1:
            count += 1
            if count >= cap:
                state[:] = [5, 504]
                break
        else:
            break
    f = cost(*ptr)
    wall = time.perf_counter() - begin
    op = float(np.linalg.norm(mat - t, 2))
    fro = math.sqrt(2 * f)
    assert abs(fro - np.linalg.norm(mat - t)) < 1e-12
    assert np.max(abs(python_ref(x) - mat)) < 2e-14
    result = dict(
        iter=count,
        nfev=nev,
        status=int(state[0]),
        info=int(state[1]),
        seconds=wall,
        op=op,
        fro=fro,
        grad_inf=float(np.max(abs(g))),
    )
    return result, x
