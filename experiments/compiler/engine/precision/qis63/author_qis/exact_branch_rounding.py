"""Exact final sphere encoding for manuscript Section 15.1.

The scalar contract is an exact ordered real with arithmetic, sign(), and
interval(bits) returning rational outward endpoints of width at most 2**-bits.
Python int and Fraction also work directly. Supply coerce=Real when a matrix
container exposes zero-imaginary Complex wrappers. No binary floats are used.

All fast paths must prove the requested discrete choice. Overlapping candidates
are resolved by exact signs. In particular, crossing an integral grid point is
harmless for nearest-integer rounding. Only a half-integer boundary matters.
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd
from operator import index


def _inttext(n):
    """Decimal text for arbitrary precision without a global digit-limit edit."""
    n = index(n)
    if not n:
        return "0"
    prefix = "-" if n < 0 else ""
    n = abs(n)
    chunks = []
    while n:
        n, part = divmod(n, 1_000_000_000)
        chunks.append(part)
    return prefix + str(chunks.pop()) + "".join(f"{j:09d}" for j in reversed(chunks))


def _text(r):
    r = Fraction(r)
    return _inttext(r.numerator) + ("/" + _inttext(r.denominator) if r.denominator != 1 else "")


def _rational(x):
    if isinstance(x, bool) or not isinstance(x, (Fraction, int)):
        raise TypeError("Directed endpoints must be exact rational numbers")
    return Fraction(x)


def _real(x):
    if isinstance(x, (int, Fraction)):
        return _rational(x)
    if not callable(getattr(x, "interval", None)) or not callable(getattr(x, "sign", None)):
        raise TypeError("Expected an exact real with interval(bits) and sign()")
    return x


def _sign(x):
    if isinstance(x, (int, Fraction)):
        return (x > 0) - (x < 0)
    result = x.sign()
    if isinstance(result, bool) or result not in (-1, 0, 1):
        raise ArithmeticError("Exact sign did not return a trichotomy")
    return int(result)


def _bounds(x, bits):
    if isinstance(x, (int, Fraction)):
        return x, x
    from .exact_branch_bounds import bounds
    lo, hi = map(_rational, bounds(x,bits))
    if lo > hi or (hi - lo) * (1 << bits) > 1:
        raise ArithmeticError("An enclosure violated the requested directed width")
    return lo, hi


def _abs_bounds(pair):
    lo, hi = pair
    return max(0, lo, -hi), max(-lo, hi)


def _largest(values, enclosures):
    """Exclude impossible maxima before any exact equality comparison."""
    magnitudes = [_abs_bounds(pair) for pair in enclosures]
    best_lower = max(lo for lo, hi in magnitudes)
    possible = [j for j, (lo, hi) in enumerate(magnitudes) if hi >= best_lower]
    # In dimension at most four a unit vector has max magnitude >= 1/2.
    # With width <= 2**-32 each surviving coordinate has a definite sign.
    directions = {}
    for j in possible:
        lo, hi = enclosures[j]
        if lo <= 0 <= hi:
            raise ArithmeticError("Largest-coordinate sign is inconsistent with the unit premise")
        directions[j] = 1 if lo > 0 else -1
    pivot = possible[0]
    comparisons = []
    for j in possible[1:]:
        # On known hemispheres this is |x_j| - |x_pivot|. Do not expand
        # either coordinate into its square or test either for being zero.
        comparison = _sign(directions[j] * values[j] - directions[pivot] * values[pivot])
        comparisons.append([j, pivot, comparison])
        if comparison > 0:
            pivot = j
    return pivot, directions[pivot], possible, comparisons


def _nearest_even(value):
    lower, rem = divmod(value.numerator, value.denominator)
    twice = rem * 2
    return lower + int(twice > value.denominator or
                       (twice == value.denominator and lower % 2 != 0))


def _chart_cell(values, enclosures, j, pivot, direction, scale):
    a, b = enclosures[j]
    lo, hi = _abs_bounds(enclosures[pivot])
    # The ratio is monotone in the numerator, and reverses its dependence
    # on the denominator when the numerator changes sign.
    left = scale * a / (1 + (hi if a >= 0 else lo))
    right = scale * b / (1 + (lo if b >= 0 else hi))
    if right - left >= 1:
        raise ArithmeticError("Unit-sphere interval is too wide to isolate a single midpoint")
    n = _nearest_even(left)
    # Strict containment also proves absence of an exact half-cell tie.
    if 2 * left > 2 * n - 1 and 2 * right < 2 * n + 1:
        method = "strict containment in one nearest-integer cell"
        tie = False
    else:
        # Unique midpoint k+1/2 in [left,right]. Multiplication by the
        # positive denominator preserves the sign of the comparison.
        k = left.numerator // left.denominator
        if 2 * left > 2 * k + 1:
            k += 1
        if not 2 * left <= 2 * k + 1 <= 2 * right:
            raise ArithmeticError("Nearest-integer midpoint isolation failed")
        comparison = _sign((2 * scale) * values[j] -
                           (2 * k + 1) * (1 + direction * values[pivot]))
        tie = comparison == 0
        n = k + int(comparison > 0 or (tie and k % 2 != 0))
        method = "exact sign at the isolated half-cell boundary"
    return n, {"coordinate": j, "rounded_integer": _inttext(n),
               "scaled_enclosure": [_text(left), _text(right)],
               "half_cell_verified": True, "exact_tie": tie,
               "verification_method": method}


def rational_sphere_exact(vector, bits, *, with_witness=False, known_unit=False,
                          coerce=None):
    """Encode one exact unit circle or local quaternion, with first-max ties.

    Pass bits=p+24 after all local fusion. known_unit=True is reserved for
    factors already proved unit by the algebraic construction. Otherwise
    the exact unit identity is tested here.
    """
    if type(known_unit) is not bool or type(with_witness) is not bool:
        raise TypeError("Premise and witness flags must be Boolean")
    if isinstance(bits, bool) or index(bits) < 0:
        raise ValueError("Chart precision must be a nonnegative integer")
    bits = index(bits)
    values = [_real(coerce(x) if coerce is not None else x) for x in vector]
    if len(values) not in (2, 4):
        raise ValueError("The source uses unit circles and unit quaternions")
    if not known_unit and _sign(sum(x * x for x in values) - 1) != 0:
        raise ValueError("Final sphere rounding requires a unit vector")
    # N times the input width is at most 2**-16. The positive denominator
    # is at least one and |x_i| <= 1, so the scaled ratio width is < 1.
    precision = max(32, bits + 16)
    boxes = [_bounds(x, precision) for x in values]
    if any(lo > 1 or hi < -1 for lo, hi in boxes):
        raise ArithmeticError("Coordinate contradicts the unit premise")
    pivot, direction, possible, comparisons = _largest(values, boxes)
    scale = 1 << bits
    coordinates = [j for j in range(len(values)) if j != pivot]
    rounded = [_chart_cell(values, boxes, j, pivot, direction, scale) for j in coordinates]
    square = sum(n * n for n, cell in rounded)
    denominator = scale * scale + square
    nums = [0] * len(values)
    nums[pivot] = direction * (scale * scale - square)
    for j, (n, cell) in zip(coordinates, rounded):
        nums[j] = 2 * scale * n
    factor = gcd(denominator, *nums)
    nums = [n // factor for n in nums]
    denominator //= factor
    if sum(n * n for n in nums) != denominator * denominator:
        raise ArithmeticError("Equation (15.3) failed")
    result = {"numerators": [_inttext(n) for n in nums], "denominator": _inttext(denominator)}
    if not with_witness:
        return result
    return result, {
        "source_equation": "15.2", "chart_bits": bits, "pivot": pivot,
        "pivot_sign": direction, "ties": "nearest_even", "pivot_ties": "first",
        "directed_precision_bits": precision,
        "directed_coordinates": [[_text(a), _text(b)] for a, b in boxes],
        "possible_maxima": possible, "exact_maximum_comparisons": comparisons,
        "cells": [cell for n, cell in rounded],
        "unit_norm_premise": "source exact gate identities" if known_unit else "recomputed exactly",
        "integer_sphere_identity": True, "per_factor_operator_error_upper": _text(Fraction(16, scale)),
    }
