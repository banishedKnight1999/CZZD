"""Certified, streaming real-root isolation for the antipodal quotient.

Work on x in (0,1) in four charts z = +/-x, +/-1/x.  A dyadic cell
(a,b) has control polynomial G(t) = (1+t)^n f((a+b*t)/(1+t)).
Descartes counts open-cell roots with multiplicities up to an even
overcount.  Test shared endpoints separately.  Small integer enclosures
usually suffice to certify simple roots, even for very tall inputs.
A finite first pass defers unresolved cells to exact squarefree isolation.
No irreducible factorisation or approximate root solver is needed.
"""
from collections import deque
from fractions import Fraction
from math import comb, lcm

from selector.projection import _Poly, _bind, _Zp, _Z, _Up, _set_str, _zclear

_shift = _bind('fmpz_poly_taylor_shift', None, _Up, _Up, _Zp)
_FAST_BITS = 1536
_FAST_DEPTH = 12


def _coeffs(psi):
    a = list(psi)
    if any(not isinstance(c, int) for c in a):
        raise TypeError('expected ascending integer coefficients')
    while a and not a[-1]:
        a.pop()
    if not a:
        raise ValueError('the zero polynomial has non-isolated roots')
    return a


def _translate(a, k=1):
    """f(x+k), preserving degree padding, including leading zeros."""
    p, q, z = _Poly(a), _Poly(), _Z()
    try:
        if _set_str(z, format(k, 'x').encode('ascii'), 16):
            raise ValueError('FLINT integer import')
        _shift(q.v, p.v, z)
    finally:
        _zclear(z)
    b = q.coeffs()
    return b + [0]*(len(a)-len(b))


def _controls(a):
    return _translate(a[::-1])[::-1]


def _variations(g):
    last, v = 0, 0
    for c in g:
        if c:
            if last and (last < 0) != (c < 0):
                v += 1
            last = c
    return v


def _split(g, rounded):
    """Left and right half controls, scaled by 2^n in exact mode.

    Left is (t+2)^n G(t/(t+2)), right is G(2t+1). In rounded mode
    divide both by 2^n, rounding each coefficient towards -infinity.
    """
    n = len(g)-1
    l, r = _controls(g), _translate(g)
    if rounded:
        return ([c >> i for i, c in enumerate(l)],
                [c >> (n-i) for i, c in enumerate(r)])
    return ([c << (n-i) for i, c in enumerate(l)],
            [c << i for i, c in enumerate(r)])


class _Signs:
    """Dyadic Horner signs with a rigorous absolute rounding budget."""
    def __init__(self, a):
        self.a = a
        self.height = max(c.bit_length() for c in a)
        self.cache = {}

    def __call__(self, j, d):
        # x=j/2^d lies in [0,1]. Each rounded coefficient and each
        # rounded multiplication adds <1 to the absolute error, always
        # with the same sign. Multiplication by x cannot increase it.
        prec = 128
        while prec < self.height + 1024:
            a = self.cache.get(prec)
            if a is None:
                s = self.height - prec
                a = [c >> s if s >= 0 else c << -s for c in reversed(self.a)]
                self.cache[prec] = a
            v = 0
            for c in a:
                v = (v*j >> d) + c
            if v > 0:
                return 1
            if v <= -2*len(a):
                return -1
            prec *= 2
        # Exact homogeneous evaluation also detects rational roots.
        v = 0
        for i, c in enumerate(reversed(self.a)):
            v = v*j + (c << (i*d))
        return (v > 0) - (v < 0)


def _map(x, sign, reciprocal):
    return sign/x if reciprocal else sign*x


def _refine(evaluate, j, d, left, sign, reciprocal, bits):
    # Exactly one simple open-cell root. Keep both endpoints strictly
    # inside the starting cell, which may itself border an exact root.
    moved_left = moved_right = False
    while not (moved_left and moved_right and
               (j >= (1 << bits) if reciprocal else d >= bits)):
        j, d = 2*j, d+1
        m = evaluate(j+1, d)
        if not m:
            x = _map(Fraction(j+1, 1 << d), sign, reciprocal)
            return x, x
        if m == left:
            j += 1
            moved_left = True
        else:
            moved_right = True
    # On reciprocal charts the width divided by the smaller absolute
    # endpoint is 1/j. On ordinary charts the width is 2^(-d).
    u = _map(Fraction(j, 1 << d), sign, reciprocal)
    v = _map(Fraction(j+1, 1 << d), sign, reciprocal)
    return min(u, v), max(u, v)


def _scan(a, sign, reciprocal, bits, pending=None, initial=None):
    """Explore open cells breadth first. Deferred cells are disjoint."""
    evaluate = _Signs(a)
    n = len(a)-1
    shift = max(0, evaluate.height-_FAST_BITS) if pending is not None else 0
    if initial is None:
        initial = [(0, 0, _controls([c >> shift for c in a]))]
    todo = deque(initial)
    if shift:
        weight = [comb(n, i) for i in range(n+1)]
    while todo:
        j, d, g = todo.popleft()
        if shift:
            # In units of 2^shift, true G_i belongs to
            # [g_i, g_i+(n+1+d)*binom(n,i)]. Initially every monomial's
            # normalised Bernstein coefficients lie in [0,1]. Subdivision
            # is convex on normalised controls, and costs one more ulp.
            if any(c <= 0 <= c+(n+1+d)*w for c, w in zip(g, weight)):
                pending.append((j, d))
                continue
        count = _variations(g)
        if count == 0:
            continue
        if count == 1:
            left = next(1 if c > 0 else -1 for c in g if c)
            yield _refine(evaluate, j, d, left, sign, reciprocal, bits)
            continue
        if pending is not None and d >= _FAST_DEPTH:
            pending.append((j, d))
            continue
        mid = 2*j + 1
        # Endpoints of children are excluded by Descartes' convention.
        if (evaluate(mid, d+1) == 0 if shift else sum(g) == 0):
            x = _map(Fraction(mid, 1 << (d+1)), sign, reciprocal)
            yield x, x
        l, r = _split(g, bool(shift))
        todo.append((2*j, d+1, l))
        todo.append((mid, d+1, r))


def _chart(a, sign, reciprocal):
    if sign < 0:
        a = [-c if i % 2 else c for i, c in enumerate(a)]
    return a[::-1] if reciprocal else a


def _cell(a, j, d):
    # Polynomial for x=(j+u)/2^d, u in (0,1).
    n = len(a)-1
    b = [c << ((n-i)*d) for i, c in enumerate(a)]
    return _controls(_translate(b, j))


def _squarefree(a):
    # z^2+4 has no real zeros. Remove all such factors before the gcd.
    p, q, powers = _Poly(a), _Poly([4, 0, 1]), []
    while q.degree <= p.degree:
        powers.append(q)
        q = q*q
    for q in reversed(powers):
        r = p.quotient(q)
        if r is not None:
            p = r
    return p.squarefree().coeffs()


def intervals(psi, bits):
    """Yield disjoint closed Fraction pairs, one per distinct real root.

    For the enclosed root z, width <= 2**(-bits) * max(1, abs(z)).
    Singletons are exact. Simple roots in the inner charts are tried
    first. The generator can be stopped as soon as a lift is accepted.
    """
    if not isinstance(bits, int) or bits < 0:
        raise ValueError('bits must be a nonnegative integer')
    a = _coeffs(psi)
    if not a[0]:
        yield Fraction(0), Fraction(0)
        a = a[next(i for i, c in enumerate(a) if c):]
    if len(a) == 1:
        return
    pending = {}
    for reciprocal in (False, True):
        for sign in (1, -1):
            f = _chart(a, sign, reciprocal)
            if not reciprocal and not sum(f):
                yield Fraction(sign), Fraction(sign)
            cells = []
            yield from _scan(f, sign, reciprocal, bits, cells)
            if cells:
                pending[sign, reciprocal] = cells
    if pending:
        s = _squarefree(a)
        for (sign, reciprocal), cells in pending.items():
            f = _chart(s, sign, reciprocal)
            initial = ((j, d, _cell(f, j, d)) for j, d in cells)
            yield from _scan(f, sign, reciprocal, bits, initial=initial)


def _eval(a, x):
    v, power = 0, 1
    for c in reversed(a):
        v = v*x.numerator + c*power
        power *= x.denominator
    return v


def _monotone_crossing(a, j, d):
    """Sufficient test on two adjacent dyadics, independent of the tree.

    Truncated simultaneous Taylor Horner at the left endpoint. Prove
    opposite endpoint signs and a derivative of fixed nonzero sign.
    Ambiguity simply sends the cell to the full Descartes test.
    """
    n, size = len(a)-1, len(a)
    if j < 0:
        j, a = -j-1, _chart(a, -1, False)
    if not n or max(j+1, 2*size) > (1 << d):
        return False
    prec = d+3072
    shift = max(c.bit_length() for c in a)-prec
    order = min(24, n)
    v = [0]*(order+1)
    right = 0
    for c in reversed(a):
        for k in range(order, 0, -1):
            v[k] = (v[k]*j >> d) + v[k-1]
        q = c >> shift if shift >= 0 else c << -shift
        v[0] = (v[0]*j >> d) + q
        right = (right*(j+1) >> d) + q
    # After r steps, the error in Taylor coefficient k is nonnegative
    # and at most 2*r^(k+1) by induction in the Horner recurrence.
    if not ((v[0] > 0 and right+2*size < 0) or
            (v[0]+2*size < 0 and right > 0)):
        return False
    error = 2*size*size
    for k in range(2, order+1):
        bound = abs(v[k]) + 2*size**(k+1)
        error += 1 + ((k*bound) >> (d*(k-1)))
    if order < n:
        # Bound the derivative tail by a geometric series with ratio
        # size/2^d <= 1/2, using |Taylor_k| <= 2^prec * size^(k+1).
        tail = (2*n*size**(order+2)) << prec
        error += 1 + (tail >> (d*order))
    return abs(v[1]) > error


def verify_interval(psi, lo, hi, bits):
    """Independent sufficient certificate, including multiple roots.

    The direct rational change of variables can be more expensive than
    the streamed search. It does not rely on the recorded search tree.
    """
    a = _coeffs(psi)
    lo, hi = Fraction(lo), Fraction(hi)
    if not isinstance(bits, int) or bits < 0 or hi < lo:
        return False
    if lo == hi:
        return _eval(a, lo) == 0
    scale = max(1, lo, -hi)
    if (hi-lo)*(1 << bits) > scale:
        return False
    # Keep reciprocal certificates dyadic. This also avoids forming the
    # product of two large, unrelated endpoint denominators.
    if scale > 1:
        lo, hi = 1/hi, 1/lo

    def test(f):
        # x = (A + W*u)/D for u in (0,1)
        if scale > 1:
            f = f[::-1]
        den = lcm(lo.denominator, hi.denominator)
        A, W = int(lo*den), int((hi-lo)*den)
        if W == 1 and den & (den-1) == 0:
            d = den.bit_length()-1
            if _monotone_crossing(f, A, d):
                return True
            g = _cell(f, A, d)
        else:
            n = len(f)-1
            b = _translate([c*den**(n-i) for i, c in enumerate(f)], A)
            g = _controls([c*W**i for i, c in enumerate(b)])
        return g[0] and g[-1] and _variations(g) == 1

    return bool(test(a) or test(_squarefree(a)))
