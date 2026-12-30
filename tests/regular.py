"""Uniform tests for CSD and the right cubic over the 1009 residue ring.
All polynomial coefficients are small residues. The largest convolution
has fewer than 295 terms, each bounded by 1008^2, so int64 suffices.
Run with assertions enabled. No numerical root approximations are used.
"""

import contextlib
import json
import re
import sys
from pathlib import Path

import anchor as a
import numpy as np
from anchor import I, P, add, det3, eye, inv, kron, mul, sc, spin, sub, tp, tr

if not __debug__:
    raise RuntimeError("enable Python assertions")


def check_source():
    src = (Path(__file__).resolve().parents[1] / "compiler/src/proxy.hpp").read_text()
    vals = list(map(int, re.search(r"anchor\[128\]\s*=\s*\{([^}]+)\}", src).group(1).split(",")))
    for i in range(8):
        for j in range(8):
            r, w = vals[(i * 8 + j) * 2 : (i * 8 + j) * 2 + 2]
            assert (r + I * w - 192 * a.V[i][j]) % P == 0
            assert (r - I * w - 247 * a.Vc[i][j]) % P == 0
    assert len(vals) == 128


def polynomial_data():
    print("Checking the anchor and interpolating reduced polynomials...", flush=True)
    result = a.verify()
    S = result["S_mod_1009_low_to_high"]
    # Reducing c^m to degree <= 2 needs at most m-2 divisions by lambda_3.
    # For the 72nd degree norm the z bound is 66+2+6*70=488.
    # Retain additional samples to catch indexing or scaling mistakes.
    rows = [a.at(j, reduction=True) for j in range(510)]
    polys = []
    for values in zip(*rows):
        g = a.interp(values[:489])
        assert all(a.ev(g, j) == v for j, v in enumerate(values))
        polys.append(g)
    return S, polys


def init(f):
    global S, n, rev
    S = np.array(f, dtype=np.int64) * inv(int(f[-1])) % P
    n = len(S) - 1
    rev = np.zeros(n, dtype=np.int64)
    rev[0] = 1
    for j in range(1, n):
        rev[j] = -(rev[:j] @ S[n - j : n]) % P


def red(v):
    v = np.array(v, dtype=np.int64) % P
    if len(v) > n:
        k = len(v) - n
        assert k <= n
        q = (np.convolve(v[-k:][::-1], rev[:k])[:k][::-1]) % P
        v = (v - np.convolve(q, S)) % P
        assert not v[n:].any()
    out = np.zeros(n, dtype=np.int64)
    out[: min(n, len(v))] = v[:n]
    return out


class A:
    """F_p[z]/S."""

    __slots__ = ("v",)

    def __init__(self, u=0):
        if isinstance(u, A):
            self.v = u.v
        elif type(u) == int:
            self.v = red([u % P])
        else:
            self.v = red(u)

    def is_zero(self):
        return not self.v.any()

    def __add__(x, y):
        if isinstance(y, N):
            return NotImplemented
        return A(x.v + A(y).v)

    __radd__ = __add__

    def __neg__(x):
        return A(-x.v)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if isinstance(y, N):
            return NotImplemented
        if type(y) == int:
            return A(x.v * (y % P))
        return A(np.convolve(x.v, y.v))

    __rmul__ = __mul__

    def __pow__(x, j):
        if j < 0:
            return x.inv() ** (-j)
        if j == 0:
            return A(1)
        if j == 1:
            return x
        t = x ** (j // 2)
        return (t * t) * x if j % 2 else t * t

    def inv(x):
        f, g = S.tolist(), a.trim(x.v.tolist())
        s, t = A(0), A(1)
        while g:
            q, r = a.divide(f, g)
            f, g, s, t = g, r, t, s - A(q) * t
        if len(f) != 1:
            raise ValueError(("nonunit", len(f) - 1))
        y = s * inv(f[0])
        assert (x * y - 1).is_zero()
        return y

    def __truediv__(x, y):
        return x * A(y).inv()


class N:
    """A[n]/(n^2-x.x). The sign of the square root need not be chosen."""

    __slots__ = ("u", "v")

    def __init__(self, u=0, v=0):
        if isinstance(u, N):
            self.u, self.v = u.u, u.v
        else:
            self.u, self.v = A(u), A(v)

    def __add__(x, y):
        y = N(y)
        return N(x.u + y.u, x.v + y.v)

    __radd__ = __add__

    def __neg__(x):
        return N(-x.u, -x.v)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if not isinstance(y, N):
            return N(x.u * y, x.v * y)
        return N(x.u * y.u + N.xx * x.v * y.v, x.u * y.v + x.v * y.u)

    __rmul__ = __mul__

    def __pow__(x, j):
        if j == 0:
            return N(1)
        if j == 1:
            return x
        y = x ** (j // 2)
        return y * y * x if j % 2 else y * y

    def norm(x):
        return x.u * x.u - N.xx * x.v * x.v

    def is_zero(x):
        return x.u.is_zero() and x.v.is_zero()


def assert_zero(x):
    if not N(x).is_zero():
        raise ArithmeticError("identity failed")


def zero_matrix(X):
    for row in X:
        for u in row:
            assert_zero(u)


checks = {}


def unit(name, x):
    if isinstance(x, N):
        x = x.norm()
    f = a.trim(A(x).v.tolist())
    deg = a.gcddeg(S.tolist(), f)
    checks[name] = dict(gcd_degree=deg, residue_sha256=a.digest(f))
    print(name, deg, flush=True)
    assert deg == 0, name


def axes(polys):
    b0, b1, b2, b3 = map(A, polys[:4])
    z = A([0, 1])
    R = []
    ib = b3.inv()
    for j, m in enumerate([70, 34, 32, 0, 2]):
        R.append([A(g) * ib**m for g in polys[4 + 3 * j : 7 + 3 * j]])
    (d0, d1, d2), p0, p1, s, q = R
    num = b0 * d2**2 - b2 * d0 * d2 + b3 * d0 * d1
    den = b1 * d2**2 - b2 * d1 * d2 + b3 * (d1 * d1 - d0 * d2)
    unit("unique_c", den)
    c = -num / den

    def plug(v):
        return v[0] + c * (v[1] + c * v[2])

    assert_zero(b0 + c * (b1 + c * (b2 + c * b3)))
    assert_zero(plug(R[0]))
    rho = -plug(p0) / plug(p1)
    assert_zero(rho * rho - plug(q))
    nu = [2 * x - z * y for x, y in zip(a.Tx, a.Tz)]
    x = [e + c * f for e, f in zip(a.e, [nu[2], A(), -nu[0]])]
    N.xx = sum(j * j for j in x)
    t = (z * z + 4) * N.xx
    unit("nonzero_H_eigenvalues", t * t - plug(s) * t + plug(q))
    return x, z, plug(s) + rho


def right(x, z, sr):
    # Y in the input basis, without normalization. Use left and right
    # i-specializations separately to retain coefficientwise conjugation.
    n = N(0, 1)
    h = n + x[2]
    unit("nonzero_spinor", h)

    def make(k, V, Vc):
        X, Y, Z = spin(k)
        W = kron(add(sc(2, X), sc(-z, Z)), eye(4))
        op = mul(tp(Vc), mul(W, V))
        col = [-x[0] + k * x[1], h]
        row = [h, x[0] - k * x[1]]
        return [
            [
                -sum(row[i] * col[j] * op[4 * i + r][4 * j + t] for i in range(2) for j in range(2))
                for t in range(4)
            ]
            for r in range(4)
        ]

    k = make(I, a.V, a.Vc)
    kb = make(-I, a.Vc, a.V)

    def right_L(k, kb):
        return mul(k, sub(sc(4 * h * h * sr, eye(4)), mul(tp(kb), k)))

    L = right_L(k, kb)
    Lb = right_L(kb, k)
    D = mul(tp(Lb), L)
    alpha = D[0][0]
    zero_matrix(sub(D, sc(alpha, eye(4))))
    unit("right_scale", alpha)

    def crossN(U, k):
        X, Y, Z = spin(k)
        E = [sc(k, kron(mul(Y, j), Y)) for j in (X, Y, Z)]
        F = [sc(-k, kron(mul(spin(-k)[1], j), spin(-k)[1])) for j in spin(-k)]
        return [[tr(mul(tp(f), mul(tp(U), mul(e, U)))) * inv(4) for f in F] for e in E]

    M = crossN(L, I)
    C = crossN(Lb, -I)
    G = mul(M, tp(C))
    H = mul(tp(C), M)
    D = sc(inv(2), add(sub(G, H), tp(sub(G, H))))
    unit("right_F", det3(D))
    unit("right_no_inactive_angle", det3(sub(sc(alpha**2, eye(3)), H)))

    # The real and imaginary parts of each quaternion vector column.
    def W(U, k):
        return [[(-k * inv(4)) * tr(mul(kron(x, y), U)) for x in spin(k)] for y in spin(k)]

    u = W(L, I)
    v = W(Lb, -I)
    A0 = sc(inv(2), add(u, v))
    B = sc(inv(2 * I), sub(u, v))
    f0 = det3(A0)
    f3 = det3(B)
    s1 = det3(add(A0, B)) - f0 - f3
    sm = det3(sub(A0, B)) - f0 + f3
    f1 = (s1 - sm) * inv(2)
    f2 = (s1 + sm) * inv(2)
    disc = (
        f1 * f1 * f2 * f2
        - 4 * f0 * f2**3
        - 4 * f1**3 * f3
        - 27 * f0 * f0 * f3 * f3
        + 18 * f0 * f1 * f2 * f3
    )
    unit("right_cubic_discriminant", disc)
    return L, Lb, alpha


def check():
    check_source()
    f, polys = polynomial_data()
    init(f)
    x, z, sr = axes(polys)
    right(x, z, sr)
    return dict(prime=P, degree=n, source_anchor_checked=True, checks=checks)


if __name__ == "__main__":
    with contextlib.redirect_stdout(sys.stderr):
        result = check()
    print(json.dumps(result, indent=2))
