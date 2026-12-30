"""Rational fidelity bounds at the endpoints and reference rate, in percentage points."""

import csv
import sys
from fractions import Fraction as Q
from math import ceil, floor, isqrt

# ID, operation, number of CNOTs, C upper bound, E upper bound
CASES = [
    (502, "QFT3", 9, "19.50", "9.25"),
    (600, "Heisenberg", 19, "39.53", "20.56"),
    (503, "Trotter", 6, "19.04", "6.55"),
    (500, "Toffoli", 6, "16.00", "8.00"),
    (501, "Fredkin", 7, "24.00", "11.00"),
]
EPSILON = Q(3, 10**10)
RATES = (Q("0.0002"), Q("0.005"), Q("0.01"))
D = 10**12


def roots(x):
    """Enclose a nonnegative square root on a decimal grid."""
    n = isqrt((D * D * x.numerator) // x.denominator)
    a, b = Q(n, D), Q(n + 1, D)
    assert a * a <= x < b * b
    return a, b


def bounds(p, device, m, C, E):
    if device == "ion":
        # lambda=Delta/(1+sqrt(1-4 Delta/3)) increases with Delta.
        x, y = roots(1 - 5 * p / 4)
        lo, hi = 1 - y, 1 - x
        u = lo / (1 + roots(1 - 4 * lo / 3)[1])
        v = hi / (1 + roots(1 - 4 * hi / 3)[0])
        assert 0 < u < v < Q(1, 100)
        A = 1 - C * v / (1 - v)
        z = 1 - 4 * u / 3
        S = 1 + z**m + 2 * (z * (1 - 2 * u)) ** m
    else:
        assert device == "atom"
        # d lies in [u,v]. Its two occurrences in s_+ act with opposite signs.
        u, v = [(w - 1) / 3 for w in roots(16 - 20 * p)]
        assert 0 < u < v < 1
        r = E * (1 - u)
        assert 0 < r < 1
        A = (1 - r) * (1 + r / 4)
        w = roots(2 * (1 + v * v))[1]
        a, b = roots(Q(2))
        plus = (w + b * (1 - u)) / 2
        minus = (w - a * (1 - v)) / 2
        assert 0 < minus < plus
        S = 2 * v**m + plus**m + minus**m
    assert 0 < A < 1
    lower = (1 + 8 * (1 - EPSILON) ** 2 * A) / 9
    upper = (8 + 4 * S**2) / 72
    return Q(floor(lower * D), D), Q(ceil(upper * D), D)


def write_check(stream):
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(
        [
            "id",
            "name",
            "model",
            "m",
            "C_upper",
            "E_upper",
            "p2",
            "CZZD_lower",
            "serial_upper",
            "gap_lower_pp",
        ]
    )
    for i, name, m, c, e in CASES:
        for device in ("ion", "atom"):
            for p in RATES:
                l, u = bounds(p, device, m, Q(c), Q(e))
                gap = 100 * (l - u)
                assert gap > Q("0.022")
                if p == RATES[1]:
                    assert gap > Q("0.45")
                w.writerow([i, name, device, m, c, e, dec(p), dec(l), dec(u), dec(gap)])


def dec(x):
    n = x * D
    assert n.denominator == 1 and n >= 0
    a, b = divmod(int(n), D)
    return f"{a}.{b:012d}"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to check the inequalities.")
    write_check(sys.stdout)
