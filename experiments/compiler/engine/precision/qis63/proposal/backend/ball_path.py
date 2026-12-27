"""Outward Bernstein and Newton root isolation, extracted from v17.

The algebraic number used by the right recovery is defined by its
polynomial and isolating interval. Every decision uses directed enclosures.
If the data do not separate a sign or a root, this evaluator raises Unresolved.
"""
from math import comb
from balls import BITS, Fraction, Unresolved, q


_SCALE = 1 << BITS


def _bounds(x):
    return [hex(x.lo), hex(x.hi)]


def _scaled(a, b):
    if a > b:
        raise Unresolved("Empty certified intersection")
    return q.interval(Fraction(a, _SCALE), Fraction(b, _SCALE))


def _sign(x):
    if x.lo > 0:
        return 1
    if x.hi < 0:
        return -1
    if x.lo == x.hi == 0:
        return 0
    return None


def _eval(p, x):
    y = p[-1]
    for a in reversed(p[:-1]):
        y = y*x + a
    return y


def _bernstein(p):
    """Degree n power to Bernstein conversion on [0,1] with outward rounding."""
    n = len(p)-1
    scaled = [a / comb(n, j) for j, a in enumerate(p)]
    return [sum((scaled[j] * comb(i, j) for j in range(i+1)), q(0))
            for i in range(n+1)]


def _subdivide(b, t):
    """de Casteljau gives enclosures of both children's controls."""
    left, right = [b[0]], [b[-1]]
    while len(b) > 1:
        b = [(x+y)/2 if t == Fraction(1, 2) else x*(1-t)+y*t
             for x, y in zip(b, b[1:])]
        left.append(b[0])
        right.append(b[-1])
    return left, right[::-1]


def _children(p, b, a, z):
    # A zero at a dyadic subdivision point must not be lost. Choose a
    # certified nonzero split in the middle half. At most n exact zeros are
    # possible for a nonzero degree-n polynomial. Ambiguity is never a sign.
    count = 1 << (len(b)-1).bit_length()
    for k in range(count+1):
        offset = (-1 if k & 1 else 1) * ((k+1)//2)
        t = Fraction(count + offset, 2*count)
        m = a+(z-a)*t
        if (m-a)*_SCALE < 1 or (z-m)*_SCALE < 1:
            continue
        v = _eval(p, q(m))
        if _sign(v) not in (-1, 1):
            continue
        left, right = _subdivide(b, t)
        # The power form sometimes separates a sign lost by subdivision.
        shared = left[-1]
        left[-1] = right[0] = _scaled(max(v.lo, shared.lo), min(v.hi, shared.hi))
        return (a, m, left), (m, z, right)
    raise Unresolved("Cannot certify a nonzero path subdivision point")


def _newton(p, a, z, deriv, s_left):
    """Contract a cell already proved to contain exactly one simple root."""
    dp = [x*i for i, x in enumerate(p) if i]
    box = q.interval(a, z)
    steps = 0
    while box.hi-box.lo > 1:
        # The derivative enclosure 'deriv' applies on [a,z]. Work on the
        # intersection even when a or z is not representable at BITS.
        m = (box.lo + box.hi)//2
        mid = _scaled(m, m)
        if not a <= Fraction(m, _SCALE) <= z:
            break
        hv = _eval(dp, box)
        d = _scaled(max(hv.lo, deriv.lo), min(hv.hi, deriv.hi))
        fm = _eval(p, mid)
        update = mid - fm/d
        lo, hi = max(box.lo, update.lo), min(box.hi, update.hi)
        # Monotonicity also allows a bisection step if the sign is proved.
        sign = _sign(fm)
        if sign == s_left:
            lo = max(lo, m)
        elif sign == -s_left:
            hi = min(hi, m)
        steps += 1
        if (lo, hi) == (box.lo, box.hi):
            break
        box = _scaled(lo, hi)
    return box, steps


def first_root(coefficients, *, with_evidence=False):
    """Smallest root in [0,1] of a real polynomial in ascending power order.

    Return its certified q enclosure, or None only for proven absence.
    The simple-root evaluator fails closed on unresolved multiple roots.
    Setting with_evidence=True also returns a replayable proof record.
    """
    p = [q(x) for x in coefficients]
    if not p:
        raise ValueError("Empty polynomial")
    while len(p) > 1 and _sign(p[-1]) == 0:
        p.pop()
    evidence = dict(method="bernstein_left_first_interval_newton",
                    bits=BITS, degree_upper=len(p)-1, excluded=[],
                    coefficient_bounds_hex=[_bounds(x) for x in p])

    def finish(value):
        evidence["root_bounds_hex"] = None if value is None else _bounds(value)
        return (value, evidence) if with_evidence else value

    if len(p) == 1:
        if _sign(p[0]) in (-1, 1):
            evidence["excluded"].append(["0", "1", _sign(p[0])])
            return finish(None)
        raise Unresolved("Constant polynomial not certified nonzero")

    controls = _bernstein(p)
    # Direct endpoint evaluation preserves exact endpoints, e.g. p(1)=0.
    controls[-1] = sum(p, q(0))
    if _sign(p[0]) == 0:
        if _sign(p[1]) not in (-1, 1):
            raise Unresolved("Cannot prove a simple root at zero")
        evidence.update(bracket=["0", "0"], derivative_sign=_sign(p[1]))
        return finish(q(0))
    if _sign(p[0]) is None:
        raise Unresolved("Unknown sign at the left endpoint")
    # Always process the left child before any point of the right child.
    stack = [(Fraction(0), Fraction(1), controls)]
    while stack:
        a, z, b = stack.pop()
        s0, s1 = _sign(b[0]), _sign(b[-1])
        if s0 in (-1, 1) and all(_sign(x) == s0 for x in b):
            evidence["excluded"].append([str(a), str(z), s0])
            continue
        diffs = [y-x for x, y in zip(b, b[1:])]
        lower, upper = min(x.lo for x in diffs), max(x.hi for x in diffs)
        if lower > 0 or upper < 0:
            if s0 not in (-1, 1) or s1 is None:
                raise Unresolved("Undecided endpoint on monotone cell")
            if s0 == s1:
                evidence["excluded"].append([str(a), str(z), s0, "monotone"])
                continue
            deriv = _scaled(lower, upper)*(len(b)-1)/(z-a)
            if _sign(deriv) not in (-1, 1):
                raise Unresolved("Lost strict derivative bound")
            evidence.update(bracket=[str(a), str(z)], signs=[s0, s1],
                            derivative_sign=_sign(deriv),
                            derivative_bounds_hex=_bounds(deriv))
            if s1 == 0:
                return finish(q(z))
            result, steps = _newton(p, a, z, deriv, s0)
            evidence["interval_newton_steps"] = steps
            return finish(result)
        left, right = _children(p, b, a, z)
        stack.extend((right, left))
    return finish(None)
