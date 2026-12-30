"""Common targets. Recompute at high precision from the same binary Gaussian draws."""

import math
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

import mpmath as mp
import numpy as np
from rational import exact_columns, rounded

seed = 8327019


def draw(i):
    gen = np.random.Generator(np.random.PCG64([seed, i]))
    if i < 500:
        return gen.standard_normal((2, 8, 8))
    return gen.standard_normal(3)


def mp_target(i, dps=100):
    with mp.workdps(dps):
        if i == 600:
            return mp.expm(-mp.j * mp.matrix(Hmat().tolist()) / 5)
        if i > 504:
            raise ValueError("unknown target")
        g = draw(i)
        if i < 500:
            Q = mp.matrix(8)
            for j in range(8):
                u = mp.matrix([mp.mpc(float(g[0, k, j]), float(g[1, k, j])) for k in range(8)])
                for k in range(j):
                    v = Q[:, k]
                    u -= v * (v.H * u)[0]
                Q[:, j] = u / mp.norm(u)
            Q[:, 7] *= mp.conj(mp.det(Q))
            return Q
        I = mp.eye(8)
        if i in (500, 501):
            Q = mp.eye(8)
            a, b = (6, 7) if i == 500 else (5, 6)
            Q[a, a] = Q[b, b] = 0
            Q[a, b] = Q[b, a] = 1
            return Q * mp.exp(-mp.j * mp.pi / 8)
        if i == 502:
            Q = mp.matrix(
                [
                    [mp.exp(2 * mp.pi * mp.j * j * k / 8) / mp.sqrt(8) for k in range(8)]
                    for j in range(8)
                ]
            )
            return Q * mp.exp(-mp.j * mp.arg(mp.det(Q)) / 8)
        if i == 503:
            # exp(-i t(XX+YY+ZZ))=exp(i t)*exp(-2 i t SWAP) on adjacent spins.
            Q = mp.eye(8)
            t = mp.mpf(1) / 5
            for x, y in [(4, 2), (2, 1)]:
                P = mp.matrix(8)
                for j in range(8):
                    k = (j ^ x ^ y) if bool(j & x) != bool(j & y) else j
                    P[k, j] = 1
                Q = mp.exp(mp.j * t) * (mp.cos(2 * t) * I - mp.j * mp.sin(2 * t) * P) * Q
            return Q
        v = mp.matrix([float(x) for x in g])
        v /= mp.norm(v)
        M = mp.matrix([[v[2], v[0] - mp.j * v[1]], [v[0] + mp.j * v[1], -v[2]]])
        Q = mp.matrix(8)
        for j, d in enumerate([3, -1, -1, -1]):
            t = mp.mpf(2 * d) / 256
            for a in range(2):
                for b in range(2):
                    Q[4 * a + j, 4 * b + j] = int(a == b) * mp.cos(t) + mp.j * M[a, b] * mp.sin(t)
        return Q


@lru_cache(None)
def target(i):
    return np.array(mp_target(i, 70).tolist(), dtype=np.complex128)


def Hmat():
    def swap(q):
        a = np.eye(8, dtype=int).reshape(2, 2, 2, 8)
        return a.swapaxes(q, q + 1).reshape(8, 8)

    return 2 * (swap(0) + swap(1) - np.eye(8, dtype=int))


def gridcheck(R, n=100):
    # Integer Taylor sum with common denominator 5^n n!, using ||H|| <= 6.
    H = Hmat().astype(object)
    d = 5**n * factorial(n)
    A = np.zeros((8, 8), dtype=object)
    B = A.copy()
    M = np.eye(8, dtype=int).astype(object)
    for k in range(n + 1):
        term = M * (d // (5**k * factorial(k))) * (-1) ** (k // 2)
        if k % 2:
            B -= term
        else:
            A += term
        M = H @ M
    D = R["denominator"]
    residual = max(
        abs(r * d - v * D)
        for arr, part in ((A, "real_numerators"), (B, "imag_numerators"))
        for r, v in zip(np.array(R[part], object).flatten(), arr.flatten())
    )
    remainder = F(6, 5) ** (n + 1) / factorial(n + 1) / (1 - F(6, 5 * (n + 2)))
    assert F(residual, d) + D * remainder < F(1, 2)
    bound = 12 * F(residual, d * D) + remainder
    assert bound < F(1, 2**64)
    return bound


# Fixed-point enclosures for the four gates and near-identity rotation.
H = 1 << 512


class B:
    __slots__ = ("l", "h")

    def __init__(self, a=0, b=None):
        if b is None:
            if isinstance(a, B):
                self.l, self.h = a.l, a.h
            else:
                x = F(a) * H
                self.l = x // 1
                self.h = -((-x) // 1)
        else:
            self.l = a
            self.h = b
        assert self.l <= self.h

    def __neg__(self):
        return B(-self.h, -self.l)

    def __add__(self, t):
        t = B(t)
        return B(self.l + t.l, self.h + t.h)

    __radd__ = __add__

    def __sub__(self, t):
        return self + (-t)

    def __rsub__(self, t):
        return (-self) + t

    def __mul__(self, t):
        t = B(t)
        q = (self.l * t.l, self.l * t.h, self.h * t.l, self.h * t.h)
        return B(min(q) // H, -((-max(q)) // H))

    __rmul__ = __mul__

    def __truediv__(self, t):
        assert type(t) == int and t > 0
        return B(self.l // t, -((-self.h) // t))

    def sqrt(self):
        assert 0 <= self.l
        return B(math.isqrt(self.l * H), math.isqrt(self.h * H) + 1)


def atan_inv(d):
    n = 120
    s = sum(F((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(n))
    u = s + F(1, (2 * n + 1) * d ** (2 * n + 1))
    return B(B(s).l, B(u).h)


pi = 16 * atan_inv(5) - 4 * atan_inv(239)
assert 3 * H < pi.l < pi.h < 4 * H


def phase(x):
    # Taylor theorem through degree 128 on [-1,1].
    x = B(x)
    assert -H <= x.l <= x.h <= H and math.factorial(129) > H
    terms = [B(0), B(0)]
    cur = B(1)
    for k in range(129):
        terms[k % 2] += cur * (-1 if k % 4 >= 2 else 1)
        cur = cur * x / (k + 1)
    return tuple(y + B(-1, 1) for y in terms)


z = (B(), B())


def cmul(v, w):
    return (v[0] * w[0] - v[1] * w[1], v[0] * w[1] + v[1] * w[0])


def add(v, w):
    return (v[0] + w[0], v[1] + w[1])


def unity(z0=(B(1), B(0))):
    return [[z0 if i == j else z for j in range(8)] for i in range(8)]


@lru_cache(None)
def family(tag):
    if tag in (500, 501):
        m = unity(phase(-pi / 8))
        a, b = (6, 7) if tag == 500 else (5, 6)
        m[a], m[b] = m[b], m[a]
        return m
    if tag == 502:
        # Positive 8th Fourier matrix has determinant i (Vandermonde).
        r = B(F(1, 8)).sqrt()
        y = phase(-pi / 16)
        v = [cmul((r, B()), y)]
        w = phase(pi / 4)
        for j in range(7):
            v.append(cmul(v[-1], w))
        return [[v[i * j % 8] for j in range(8)] for i in range(8)]
    if tag == 503:
        c, s = phase(F(2, 5))
        u = phase(F(1, 5))
        m = unity()
        for x, y in ((4, 2), (2, 1)):
            v = []
            for j in range(8):
                k = (j ^ x ^ y) if bool(j & x) != bool(j & y) else j
                v.append(
                    [
                        cmul(u, add(cmul((c, B()), m[j][t]), cmul((B(), -s), m[k][t])))
                        for t in range(8)
                    ]
                )
            m = v
        return m
    if tag == 504:
        a = [F(float(u)) for u in draw(tag)]
        s = 1 / sum(x * x for x in a)
        x, y, w = [B(j) * B(s).sqrt() for j in a]
        m = [[z] * 8 for j in range(8)]
        for j, d in enumerate((3, -1, -1, -1)):
            c, t = phase(F(d, 128))
            m[j][j] = (c, t * w)
            m[j + 4][j + 4] = (c, -t * w)
            m[j][j + 4] = (t * y, t * x)
            m[j + 4][j] = (-t * y, t * x)
        return m
    raise ValueError(tag)


@lru_cache(128)
def columns(i):
    return exact_columns(draw(i))


def rational(i, p=27):
    """Return a rounded matrix and a certified upper bound on its input error."""
    if not 1 <= p <= 250 or i < 0:
        raise ValueError("target index or precision")
    bits = p + 100
    if i < 500:
        return rounded(*columns(i), bits, r=p + 200)
    D = 1 << bits
    data = {"denominator": D}
    parts = ("real_numerators", "imag_numerators")
    if i == 600:
        with mp.workprec(bits + 160):
            q = mp_target(i, 180)
            for key, f in zip(parts, (mp.re, mp.im)):
                data[key] = [[int(mp.nint(f(q[x, y]) * D)) for y in range(8)] for x in range(8)]
        return data, gridcheck(data, 150)
    m = family(i)
    sq = 0
    for a, key in enumerate(parts):
        block = []
        for row in m:
            values = []
            for z in row:
                v = z[a]
                y = round(F(v.l + v.h, 2 * (H // D)))
                err = max(abs(v.l - y * (H // D)), abs(v.h - y * (H // D)))
                sq += err**2
                values.append(y)
            block.append(values)
        data[key] = block
    bound = F(math.isqrt(sq) + 1, H)
    assert bound < F(1, 1 << (p + 37))
    return data, bound


if __name__ == "__main__":
    import argparse
    import json

    cli = argparse.ArgumentParser(description="Generate a rational target on the precision grid.")
    cli.add_argument("index", type=int)
    cli.add_argument("p", type=int)
    a = cli.parse_args()
    print(json.dumps(rational(a.index, a.p)[0]))
