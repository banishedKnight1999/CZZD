"""Standalone SU(8) checker. Requires only Python 3.9+ and its standard library.

Usage: python3 su8_certify_fast.py target.json result.json --epsilon 1e-8
The requested epsilon and zero-radius target are external inputs. Only the
'encoded' word is read from result.json. Acceptance uses exact integers.
"""
import argparse
import json
import math
from fractions import Fraction
from itertools import product
from pathlib import Path


def _require(ok, msg):
    if not ok:
        raise ValueError(msg)


def _integer(s):
    if type(s) is int:
        return s
    _require(isinstance(s, str), "Integer or decimal integer string expected")
    t = s[1:] if s.startswith("-") else s
    _require(t.isascii() and t.isdecimal(), "Invalid decimal integer")
    # Parse in blocks without changing the interpreter-wide digit limit.
    n = 0
    for j in range(0, len(t), 18):
        block = t[j:j+18]
        n = n * 10**len(block) + int(block)
    return -n if s.startswith("-") else n


def _array(x, n):
    _require(isinstance(x, (tuple, list)) and len(x) == n, f"Expected {n} entries")
    return x


def _mul(a, b):
    r, s = a
    u, v = b
    return r*u-s*v, r*v+s*u


def _matmul(a, b):
    def dot(row, col):
        return tuple(map(sum, zip(*(_mul(x, y) for x, y in zip(row, col)))))
    cols = list(zip(*b))
    return [[dot(row, col) for col in cols] for row in a]


def _identity(d=1):
    return [[(d if i == j else 0, 0) for j in range(8)] for i in range(8)]


def _det(a):
    # Laplace expansion on the last row of each minor of the first k rows.
    minors = [(1, 0)]
    for mask in range(1, 256):
        row = a[bin(mask).count("1")-1]
        r = s = 0
        sign = 1
        bits = mask
        while bits:
            j = bits.bit_length()-1
            bit = 1 << j
            u, v = _mul(row[j], minors[mask ^ bit])
            r += sign*u
            s += sign*v
            sign = -sign
            bits ^= bit
        minors.append((r, s))
    return minors[-1]


def _target(target):
    def part(key):
        return [[_integer(x) for x in _array(row, 8)]
                for row in _array(target[key], 8)]
    re, im = part("real_numerators"), part("imag_numerators")
    d = _integer(target["denominator"])
    _require(d > 0, "Target denominator must be positive")
    a = [list(zip(r, s)) for r, s in zip(re, im)]
    adj = [[(x, -y) for x, y in col] for col in zip(*a)]
    _require(_matmul(adj, a) == _identity(d*d), "Target not unitary")
    _require(_det(a) == (d**8, 0), "Target determinant not one")
    return a, d


def _sphere(record, size):
    d = _integer(record["denominator"])
    v = tuple(map(_integer, _array(record["numerators"], size)))
    _require(d > 0 and sum(x*x for x in v) == d*d, "Invalid rational sphere")
    return v, d


def _reconstruct(encoded):
    layers = encoded["interaction_layers"]
    _require(isinstance(layers, (tuple, list)) and len(layers) <= 8, "Invalid A count")
    m = len(layers)
    k_layers = _array(encoded["local_layers"], m+1)
    value, den, active = _identity(), 1, 0
    for j, layer in enumerate(k_layers):
        if j:
            edges = [_sphere(edge, 2) for edge in _array(layers[j-1], 3)]
            if m == 8 and j in (3, 7):
                v, d = edges[1 if j == 3 else 0]
                _require(v == (d, 0), f"Invalid zero-edge constraint on A{j}")
            den *= math.prod(d for _, d in edges)
            active += sum(v != (d, 0) for v, d in edges)
            for r, (x, y, z) in enumerate(product((1, -1), repeat=3)):
                phase = (1, 0)
                for ((a, b), _), sign in zip(edges, (x*y, x*z, y*z)):
                    phase = _mul(phase, (a, sign*b))
                value[r] = [_mul(phase, t) for t in value[r]]
        k = [[(1, 0)]]
        for wire, gate in enumerate(_array(layer, 3)):
            v, d = _sphere(gate, 4)
            if m == 8 and wire == 0 and 1 <= j <= 7:
                if j in (3, 5):
                    ok = tuple(2*t for t in v) == (d, -d, -d, d)
                else:
                    ok = v == (d, 0, 0, 0)
                _require(ok, f"Invalid first-qubit gate on K{j}")
            den *= d
            w, x, y, z = v
            local = [[(w, z), (y, x)], [(-y, x), (w, -z)]]
            k = [[_mul(a, b) for a in row for b in sub] for row in k for sub in local]
        value = _matmul(k, value)
    return value, den, m, active


def verify(target, encoded, epsilon):
    """Return JSON-safe evidence on success. Raise ValueError on rejection."""
    try:
        _require(isinstance(epsilon, (str, Fraction)), "Supply exact epsilon")
        eps = Fraction(epsilon)
        _require(0 < eps < 1, "Expected 0 < epsilon < 1")
        u, d = _target(target)
        w, e, m, active = _reconstruct(encoded)
    except (KeyError, TypeError, ZeroDivisionError, IndexError) as exc:
        raise ValueError("Malformed input") from exc
    num = sum((a*d-b*e)**2 for wr, ur in zip(w, u)
              for wx, ux in zip(wr, ur) for a, b in zip(wx, ux))
    den = (d*e)**2
    _require(num*eps.denominator**2 < den*eps.numerator**2,
             "Strict Frobenius bound failed")
    # This decimal display never controls acceptance. Scale before square root.
    shift = (den.bit_length() - num.bit_length()) // 2 if num else 0
    residual = math.ldexp(math.sqrt((num << (2*shift))/den), -shift)
    return dict(passed=True, A_count=m, active_pair_factors=active,
                fixed_G_template_checked=(m == 8), target_exact_SU8=True,
                residual_frobenius=residual,
                exact_test=dict(condition="N * b^2 < D * a^2, ||W-U||_F^2=N/D, epsilon=a/b",
                                N=hex(num), D=hex(den), a=hex(eps.numerator),
                                b=hex(eps.denominator)))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target", type=Path)
    cli.add_argument("result", type=Path)
    cli.add_argument("--epsilon", required=True)
    args = cli.parse_args()
    try:
        target = json.loads(args.target.read_text(), parse_int=_integer)
        encoded = json.loads(args.result.read_text(), parse_int=_integer)["encoded"]
        print(json.dumps(verify(target, encoded, args.epsilon), indent=2))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        cli.exit(1, f"Rejected: {exc}\n")
