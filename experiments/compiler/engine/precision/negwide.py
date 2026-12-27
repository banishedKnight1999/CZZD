"""Certified local lifts of isolated real roots of Psi.

The projection is used only to supply a search interval. Search evaluates
a binary cubic at the midpoint spinor and refines its real branches. The
proof uses the original equations B = marker(L0 + sqrt(Q) K) = 0 on Q > 0.
Neither cubic root accuracy nor a numerical test on the squared marker is
part of that proof. Failure is inconclusive, including at singular roots.
"""
from dataclasses import replace
from fractions import Fraction
from math import isqrt

from selector.forms import blocks, equations, moment, polar, marker


class _Unresolved(ValueError):
    """This box did not prove a smooth physical zero."""


def _arithmetic(precision):
    """Intervals [l,h]/S and first derivatives, S = 2**precision."""
    S = 1 << precision

    class Ball:
        __slots__ = ('l', 'h')

        def __init__(self, l, h):
            self.l, self.h = l, h

        def __neg__(self):
            return Ball(-self.h, -self.l)

        def __add__(self, other):
            if isinstance(other, int):
                return Ball(self.l + S*other, self.h + S*other)
            if not isinstance(other, Ball):
                return NotImplemented
            return Ball(self.l + other.l, self.h + other.h)

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-other)

        def __mul__(self, other):
            if isinstance(other, int):
                a, b = self.l*other, self.h*other
                return Ball(a, b) if other >= 0 else Ball(b, a)
            if not isinstance(other, Ball):
                return NotImplemented
            z = (self.l*other.l, self.l*other.h, self.h*other.l, self.h*other.h)
            return Ball(min(z) >> precision, -((-max(z)) >> precision))

        __rmul__ = __mul__

        def sqrt(self):
            if self.l <= 0:
                raise _Unresolved('Q is not strictly positive throughout the box')
            return Ball(isqrt(S*self.l), isqrt(S*self.h-1) + 1)

        def mid(self):
            return (self.l + self.h) // 2

        def bound(self):
            return max(abs(self.l), abs(self.h))

    class Jet:
        __slots__ = ('v', 'dt', 'dw')

        def __init__(self, value, dt, dw):
            self.v, self.dt, self.dw = value, dt, dw

        def __neg__(self):
            return Jet(-self.v, -self.dt, -self.dw)

        def __add__(self, other):
            if isinstance(other, Jet):
                return Jet(self.v + other.v, self.dt + other.dt, self.dw + other.dw)
            return Jet(self.v + other, self.dt, self.dw)

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-other)

        def __mul__(self, other):
            if isinstance(other, Jet):
                return Jet(self.v * other.v, self.dt*other.v + self.v*other.dt,
                           self.dw*other.v + self.v*other.dw)
            return Jet(self.v * other, self.dt * other, self.dw * other)

        __rmul__ = __mul__

        def sqrt(self):
            r = self.v.sqrt()
            f = Ball(S*S // (2*r.h), -((-S*S) // (2*r.l)))
            return Jet(r, self.dt*f, self.dw*f)

    return Ball, Jet


def _chart(f, inverse_t, inverse_y):
    # Padded forms have the same bidegree (1, 4) in every entry.
    def change(M):
        def transform(cell):
            rows = reversed(cell) if inverse_t else cell
            return [r[::-1] if inverse_y else r for r in rows]
        return [[transform(cell) for cell in row] for row in M]
    return replace(f, H=change(f.H), K=change(f.K))


def _cubic(f, w, S):
    """Exact homogeneous cubic at (1,w/S) in the selected output chart."""
    powers = [S**(4-i)*w**i for i in range(5)]

    def vector(cell):
        return [tuple(sum(z[k]*p for z, p in zip(row, powers)) for k in range(2))
                for row in cell]

    H = [[vector(cell) for cell in row] for row in f.H]

    def m(a, b):
        return moment([[(a*x+b*z, a*y+b*j) for (x, y), (z, j) in row] for row in H])

    c0, c3, p, n = m(1, 0), m(0, 1), m(1, 1), m(1, -1)
    return c0, (p-n)//2-c3, (p+n)//2-c0, c3


def _seeds(cubic, S, depth):
    """Subdivide the four compact signed charts in the Bernstein basis.

    Interior roots require control values of both signs. We may retain
    extra seeds because only the subsequent contraction test accepts one.
    """
    if not any(cubic):
        return
    for inverse in (False, True):
        a, b, c, d = cubic[::-1] if inverse else cubic
        if a == 0:
            yield 0, inverse
        for sign in (1, -1):
            # Three times the Bernstein coefficients on 0 <= sign*t <= 1.
            coeffs = (3*a, 3*a+sign*b, 3*a+2*sign*b+c, 3*(a+c+sign*(b+d)))
            if coeffs[-1] == 0 and not inverse:
                yield sign*S, inverse
            stack = [(0, S, depth, coeffs)]
            while stack:
                l, h, remaining, v = stack.pop()
                if min(v) >= 0 or max(v) <= 0:
                    continue
                mid = (l+h)//2
                if not remaining:
                    yield sign*mid, inverse
                    continue
                i, j, k, m = v
                z = i + 3*(j+k) + m
                if not z:
                    yield sign*mid, inverse
                stack.append((mid, h, remaining-1,
                              (z, 2*(j+2*k+m), 4*(k+m), 8*m)))
                stack.append((l, mid, remaining-1,
                              (8*i, 4*(i+j), 2*(i+2*j+k), z)))


def _evaluator(f, precision):
    S = 1 << precision
    Ball, Jet = _arithmetic(precision)
    zero, one = Ball(0, 0), Ball(S, S)
    factors = None
    gain=None

    def scale(n):
        return Ball(n*S // f.scale, -((-n*S) // f.scale))

    def factor(M):
        def mid(x):
            return x.v.mid() if isinstance(x, Jet) else x.mid()
        peak = max(abs(mid(x)) for row in M for entry in row for x in entry)
        return 1 << max(0, precision-peak.bit_length()) if peak else 1

    def mult(M, k):
        return M if k == 1 else [[(k*x, k*y) for x, y in row] for row in M]

    def evaluate(t, w, radius, slopes=True):
        nonlocal factors,gain
        a, b = Ball(t-radius, t+radius), Ball(w-radius, w+radius)
        if slopes:
            a, b = Jet(a, one, zero), Jet(b, zero, one)
        H, K = blocks(f, a, b, scale)
        # Near a product gate K may be tiny. On Q > 0 the two equations
        # scale by h^3 and k^36 under H -> h H, K -> k K, for h,k > 0.
        # Freeze these exact powers of two across the point and box calls:
        # derivatives and the contraction then refer to the same function.
        if factors is None:
            factors = factor(H), factor(K)
        h, k = factors
        H=mult(H,h);K=mult(K,k)
        q,L=polar(K)
        r=q.sqrt()
        X=[[(z[0]-r*v[0],z[1]-r*v[1]) for z,v in zip(l,m)]for l,m in zip(L,K)]
        # The negative polar numerator can vanish to high order near a repeated
        # spectrum. Multiplication by a fixed positive power of two preserves
        # all zero sets and scales the determinant by its twelfth power.
        if gain is None: gain=factor(X)
        return moment(H),marker(mult(X,gain)),q

    return evaluate


def _linearization(evaluate, t, w):
    B, F, _ = evaluate(t, w, 0)
    a, b = B.dt.mid(), B.dw.mid()
    c, d = F.dt.mid(), F.dw.mid()
    det = a*d - b*c
    if not det:
        raise _Unresolved('singular midpoint Jacobian')
    return B.v, F.v, ((d, -b), (-c, a)), det


def _certify(f, lo, hi, bits, precision, point, radius, inverse):
    """Validate a Krawczyk inclusion with integer inequalities.

    Let A/S be the exact midpoint Jacobian used for preconditioning and
    C = S adj(A) / det(A). For G = (B,F) certify that x -> x - C G(x)
    is a strict contraction mapping the closed box into its interior.
    Multiplication by |det(A)| S clears denominators in each row bound.
    """
    t, w = point
    inv_t, inv_y = inverse
    S = 1 << precision
    if radius <= 0 or radius << bits > S or w <= radius:
        raise _Unresolved('invalid radius or spinor chart')
    # The entire proof box projects inside the specified z interval.
    def z(k):
        v = Fraction(k*k - S*S, S*k)
        return -v if inv_y else v
    lower, upper = sorted((z(w-radius), z(w+radius)))
    if not lo <= lower < upper <= hi:
        raise _Unresolved('lift lies outside the supplied projection interval')
    evaluate = _evaluator(_chart(f, inv_t, inv_y), precision)
    b, g, adj, det = _linearization(evaluate, t, w)
    B, F, _ = evaluate(t, w, radius)  # sqrt rejects Q <= 0
    for i, (r, s) in enumerate(adj):
        deviation = (b*r + g*s).bound()
        row = 0
        for j, (h, k) in enumerate(((B.dt, F.dt), (B.dw, F.dw))):
            e = h*r + k*s
            center = det if i == j else 0
            row += max(abs(center-e.l), abs(center-e.h))
        if S*deviation + radius*row >= abs(det)*radius:
            raise _Unresolved("strict contraction or inclusion failed")

    def pair(k, reciprocal):
        a, b = Fraction(1), Fraction(k, S)
        return (b, a) if reciprocal else (a, b)
    spin = pair(w, inv_y)
    return f.axis(pair(t, inv_t), spin), spin


def _ratio(q):
    return [hex(q.numerator), hex(q.denominator)]


def replay(f, info):
    """Recheck the physical-zero proof and return the rational representatives.

    Does not check the caller's separate projection isolation certificate.
    The radius is in the two chart coordinates, not on the normalized axes.
    """
    try:
        if info['method'] != 'dyadic_krawczyk':
            raise ValueError('wrong method')
        bits, precision = info['bits'], info['working_bits']
        if type(bits) is not int or type(precision) is not int or bits < 1 or precision < bits:
            raise ValueError('invalid precision')
        point = tuple(int(x, 16) for x in info['point'])
        radius = int(info['radius'], 16)
        inverse = tuple(info['reciprocal'])
        if not all(type(x) is bool for x in inverse):
            raise ValueError('invalid chart')
        lo, hi = (Fraction(int(a, 16), int(b, 16)) for a, b in info['z_interval'])
        return _certify(f, lo, hi, bits, precision, point, radius, inverse)
    except (TypeError, KeyError, ZeroDivisionError) as exc:
        raise ValueError('malformed lift certificate') from exc


def lift(f, lo, hi, bits):
    """Try a regular physical lift over lo <= z = y - 1/y <= hi.

    Return (x, spin, certificate) or None. The representatives are exact
    rational chart midpoints. Only the proof box contains an exact solution.
    A singular or unresolved lift still requires the exact fallback.
    """
    if type(bits) is not int or bits < 1:
        raise ValueError('bits must be a positive integer')
    lo, hi = Fraction(lo), Fraction(hi)
    if hi <= lo:
        return None
    precision = 4*bits + 224
    S = 1 << precision
    z = (lo + hi)/2
    width = (hi-lo)/max(1, abs(z))
    seed_bits = min(bits, width.denominator.bit_length()-width.numerator.bit_length())
    inverse_y = z > 0
    k = round(abs(z)*S)
    # Use the smaller of y and 1/y, with no cancellation for large |z|.
    w0 = 2*S*S // (isqrt(k*k+4*S*S)+k)
    output = _chart(f, False, inverse_y)
    for t, inverse_t in _seeds(_cubic(output, w0, S), S, bits+12):
        w = w0
        inverse = inverse_t, inverse_y
        evaluate = _evaluator(_chart(f, *inverse), precision)
        try:
            # Cheap filter on a much larger box. Never certifies a seed.
            _, F, _ = evaluate(t, w, S >> max(8, 2*seed_bits//3), slopes=False)
            if F.l > 0 or F.h < 0:
                continue
            for _ in range(5):
                B, F, adj, det = _linearization(evaluate, t, w)
                dt, dw = ((r*B.mid() + s*F.mid())*S // det for r, s in adj)
                t, w = t-dt, w-dw
                if max(abs(dt), abs(dw)) < (S >> (bits+48)):
                    break
            radius = S >> (bits+48)
            x, spin = _certify(f, lo, hi, bits, precision, (t, w), radius, inverse)
        except _Unresolved as exc:
            print(exc)
            continue
        return x, spin, dict(method='dyadic_krawczyk', bits=bits,
                             working_bits=precision, point=[hex(t), hex(w)],
                             radius=hex(radius), reciprocal=list(inverse),
                             z_interval=[_ratio(lo), _ratio(hi)])
    return None
