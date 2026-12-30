"""Return a central phase of SU(2^n) without an ancilla.
Time order. Z and ZZ entries are integer multiples of pi/(2*2^n).
An h instruction is +iH or -iH. Grouped ZZ terms have one common qubit.
"""

from math import comb


def count(n):
    return 4 * ((comb(n, 2) + 1) // 2)


def extra(n):
    return count(n) if n >= 9 else 0


def fourier(n):
    # Group all pairs whose earlier index is already transformed and whose
    # later index is still untransformed. The last incomplete block can need
    # one singleton. A bit reversal on the output is accounted for in D.
    out = []
    edges = set()
    used = 0

    def had(i):
        nonlocal used
        assert i == used
        out.append(["h", i, 1])
        used += 1

    def couple(*pairs):
        assert 1 <= len(pairs) <= 2 and len(set(sum(pairs, ()))) <= 3
        layer = ["zz"]
        for i, j in pairs:
            assert 0 <= i < used <= j < n and (i, j) not in edges
            edges.add((i, j))
            m = 1 << (n - 1 - (j - i))
            out.extend([["z", i, -m], ["z", j, -m]])
            layer.extend([i, j, m])
        out.append(layer)

    for i in range(0, n, 4):
        width = min(4, n - i)
        had(i)
        if width == 1:
            break
        if width == 2:
            couple((i, i + 1))
            had(i + 1)
            break
        couple((i, i + 1), (i, i + 2))
        had(i + 1)
        if width == 3:
            couple((i + 1, i + 2))
            had(i + 2)
            break
        couple((i + 1, i + 2), (i + 1, i + 3))
        had(i + 2)
        couple((i, i + 3), (i + 2, i + 3))
        had(i + 3)
        for j in range(i + 4, n):
            couple((i, j), (i + 1, j))
            couple((i + 2, j), (i + 3, j))
    assert used == n and len(edges) == comb(n, 2)
    assert 4 * sum(s[0] == "zz" for s in out) == count(n)
    return out


def inverse(ops):
    out = []
    for v in reversed(ops):
        r = v.copy()
        if r[0] == "zz":
            for j in range(3, len(r), 3):
                r[j] = -r[j]
        else:
            r[2] = -r[2]
        out.append(r)
    return out


def program(n, j):
    if not 0 <= j < (1 << n):
        raise ValueError("central exponent")
    F = fourier(n)
    # D diag(exp(2*pi*i*x/N)), X|x> = |x+1 mod N>.
    # F here is the positive Fourier transform followed by a bit reversal.
    # Any scalar in X or D cancels against its adjoint.
    X = F + [["z", q, -2 * (1 << q)] for q in range(n)] + inverse(F)
    D = [["z", q, (-2 * j * (1 << (n - 1 - q))) % (4 << n)] for q in range(n)]
    return inverse(X) + inverse(D) + X + D
