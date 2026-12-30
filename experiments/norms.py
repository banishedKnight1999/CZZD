"""Bound the operator norm by integer tests for positive definiteness."""

from fractions import Fraction as F

import checker
import numpy as np
import wire


def positive(A):
    """Sylvester's criterion by fraction-free elimination on a real symmetric matrix."""
    n = len(A)
    previous = 1
    for k in range(n):
        pivot = A[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                x, rem = divmod(pivot * A[i][j] - A[k][i] * A[k][j], previous)
                assert not rem
                A[i][j] = x
        previous = pivot
    return True


def interval(W, d, R, radius, p):
    den = 1 << (p + 100)
    assert den == R["denominator"]

    # Matrix D = round(2^(p+100) W) - 2^(p+100) R. W stores columns.
    def component(k, field):
        M = []
        for i in range(8):
            line = []
            for j in range(8):
                x = W[j][i][k] * den
                q = (2 * x + d) // (2 * d)
                assert 2 * abs(x - q * d) <= d
                line.append(q - R[field][i][j])
            M.append(line)
        return M

    A = component(0, "real_numerators")
    B = component(1, "imag_numerators")
    D = [a + [-x for x in b] for a, b in zip(A, B)] + [b + a for a, b in zip(A, B)]
    G = [[sum(r[i] * r[j] for r in D) for j in range(16)] for i in range(16)]
    # The realification preserves operator norm. The combined norm error
    # of W rounding and U rounding is <= sqrt(32)/2^(p+100) + radius.
    pad = F(6, 1 << 100) + radius * (1 << p)
    scale = 10**24
    assert pad < F(1, scale)

    def test(k):
        # ||D||_op < 2^100 k/scale iff this matrix is positive definite.
        return positive(
            [[(k * k << 200) * (i == j) - scale**2 * G[i][j] for j in range(16)] for i in range(16)]
        )

    # Find two successive integers whose exact positivity tests disagree.
    mu = np.linalg.norm(np.asarray(D, dtype=float), 2)
    center = round(mu * scale / 2**100)
    radius = 10**10
    while True:
        lo = max(center - radius, 0)
        hi = center + radius
        if test(hi) and not test(lo):
            break
        radius *= 2
    while hi - lo > 1:
        k = (lo + hi) // 2
        if test(k):
            hi = k
        else:
            lo = k
    assert not test(lo) and test(hi)
    return max(lo - 1, 0), hi + 1, scale


def error_interval(word, target, radius, p):
    columns, d = checker.reconstruct(checker.decode(wire.decode(word)))
    lo, hi, scale = interval(columns, d, target, radius, p)
    return lo / (scale << p), hi / (scale << p)
