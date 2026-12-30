import ctypes as ct
from pathlib import Path

import numpy as np

here = Path(__file__).resolve().parent
fn = ct.CDLL(str(here.parent / "build" / "ray.so")).best
fn.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p]
fn.restype = ct.c_double
S = np.eye(64).reshape(8, 8, 64)
P = np.stack(
    [(S[i, j] + S[j, i]) / np.sqrt(2 + 2 * (i == j)) for i in range(8) for j in range(i + 1)]
).T.copy()


def twist(T):
    return T.reshape((8,) * 4, order="F").transpose(0, 3, 1, 2).reshape(64, 64, order="F")


def pure(T, n=8, seed=123, its=140):
    X = np.random.default_rng(seed).standard_normal((n, 8, 2)).view(np.complex128).reshape(n, 8)
    h = (T + T.conj().T) / 2
    base = np.trace(h).real / 64
    A = np.ascontiguousarray(h - np.eye(64) * base)
    vals, g = np.zeros(n), np.zeros(n)
    ans = fn(A.ctypes.data, X.ctypes.data, n, its, vals.ctypes.data, g.ctypes.data) + base
    k = vals.argmin()
    x = X[k].copy()
    v = np.kron(x.conj(), x)
    w = np.kron(x, x)
    assert np.max(abs(np.linalg.norm(x) - 1)) < 1e-10 and abs(v.conj() @ T @ v - ans) < 1e-10
    HH = twist(h)
    assert abs(w.conj() @ HH @ w - ans) < 1e-10
    H = P.T @ HH @ P
    low = np.linalg.eigvalsh(H)[0]
    return dict(
        witness=ans,
        grad=g[k],
        spectral=low,
        spread=vals.max() - vals.min(),
        repeats=int(np.sum(vals <= vals.min() + 1e-9)),
    ), x
