"""Check the targets, circuit words and the (C,E) constants in Proposition D.8."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor

import checker
import wire
from endpoints import EPSILON

D = 10**12


def down(x):
    return Q(floor(x * D), D)


def up(x):
    return Q(ceil(x * D), D)


def atan(x):
    assert 0 <= x <= Q(1, 2)
    # Alternating series through the negative term with k = 25.
    value = sum((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(26))
    return value, value + x**53 / 53


p0, p1 = atan(Q(1, 5))
q0, q1 = atan(Q(1, 239))
A0, A1 = 4 * p0 - q1, 4 * p1 - q0


@lru_cache(None)
def folded(c, s):
    # Enclose the signed principal angle modulo pi/2, in units pi/4.
    assert c >= 0
    if min(abs(c), abs(s)) == 0:
        return Q(0), Q(0)
    if c == abs(s):
        return (Q(1), Q(1)) if s > 0 else (Q(-1), Q(-1))
    a = abs(s)
    x = Q(min(a, c), max(a, c))
    if 2 * x <= 1:
        l, h = atan(x)
        lo, hi = l / A1, h / A0
    else:
        l, h = atan((1 - x) / (1 + x))
        lo, hi = 1 - h / A0, 1 - l / A1
    lo, hi = down(lo), up(hi)
    assert 0 <= lo <= hi <= 1
    return (lo, hi) if (s > 0) == (a < c) else (-hi, -lo)


def estimate(row):
    ab = [max(h, -l) for l, h in row]
    m = sum(x > 0 for x in ab)
    if m == 0:
        return 0, 0, 0
    count = 2 if m == 1 else 3
    # Twice the largest absolute row sum of the normalized coupling matrix.
    drive = 2 * (sum(ab) - min(ab))
    if m == 1:
        return count, drive, 2 * max(ab)
    # Each shift adds a local Z product. An upper bound for any one
    # representative is sufficient to bound the minimum echo duration.
    upper = []
    for shift in product((0, 1, -1), repeat=3):
        x = [(l + 2 * z, h + 2 * z) for (l, h), z in zip(row, shift)]
        dots = [
            sum(l if s == 1 else -h for (l, h), s in zip(x, signs))
            for signs in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
        ]
        upper.append(-min(dots))
    return count, drive, 3 * min(upper)


def resources(packet, t, c, exposure):
    e = Q(wire.check(packet, t, 27)["bound"])
    blob = wire.decode(packet)
    th = [[(Q(0), Q(0))] * 3 for _ in range(8)]
    for j, mask, k, v, d, _ in checker.factors(*checker.read_frame(blob)):
        if mask in (6, 5, 3):
            th[j - 1][(6, 5, 3).index(mask)] = folded(*v) if v else (Q(1), Q(1))
    parts = [estimate(row) for row in th]
    count, drive, E = map(sum, zip(*parts))
    # Layer 6 contains pi/4, so the true exposure is at least 2.
    assert th[5][0] == (1, 1) and E >= 2 and E == up(E)
    assert e < EPSILON and count + drive <= Q(c)
    # Include the tie tolerance for each active atom in each layer.
    assert E + 24 * Q(1, 10**13) <= Q(exposure)
    return count + drive, E, e
