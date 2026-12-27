"""Exact projective section solver for the nonsingular chart.

A form F[i][j] multiplies a**(d-i)*b**i*u**(e-j)*v**j.
The two degrees come from its *padded* shape. Each supplied form may
carry its own positive scale. In particular Z must be supplied directly.
The solver uses the compactness refinement of Appendix B.4: projection
roots and infinity suffice, without samples in the open intervals.
"""
from __future__ import annotations

import ctypes as ct
from fractions import Fraction
import sys
from pathlib import Path


from author_qis import exact_scalar as s, exact_numberfield as nf

Real = s.Real
b = s._backend
_NAMES = ('B', 'Z', 'q', 'P0', 'P1')
_QUOTIENT_DEGREE = 648
_INF = (Real(0), Real(1))
_ZERO = (Real(1), Real(0))
_SET_HEX = ct.CFUNCTYPE(ct.c_int, ct.POINTER(b.fmpz_struct), ct.c_char_p, ct.c_int)(
    ('fmpz_set_str', b.libflint))


def _canonical(pair):
    a, c = map(Real, pair)
    if a.is_zero():
        if c.is_zero():
            raise ValueError('Zero vector is not a projective coordinate')
        return _INF
    return Real(1), c / a


def _integer(c):
    if type(c) is not int:
        raise TypeError('Expected integer form coefficient')
    if c.bit_length() < 63:
        return b.ZZ(c)
    # A single power-of-two radix import also works for million-bit rows.
    value = b.ZZ(0)
    if _SET_HEX(value._ref, format(c, 'x').encode('ascii'), 16):
        raise ArithmeticError('Failed to import a large coefficient')
    return value


def _integers(row):
    return [_integer(c) for c in row]


def _root_list(poly):
    """Ascending distinct real roots, retaining their exact embeddings."""
    if len(poly) < 2:
        return []
    roots, _ = poly.roots(domain=b.AA)
    return [Real._from_raw(v, checked=True) for v in sorted(roots)]


def _affine_roots(projection):
    """Yield distinct finite real roots of a nonzero integer polynomial."""
    k = next(i for i, c in enumerate(projection) if c)
    if k:
        yield Real(0)
    poly = nf.QPOLY(_integers(projection[k:]))
    # Try a few cheap exact sections before isolating a large polynomial.
    # Deflate all their multiplicities so every section is visited once.
    for value in (-1, 1, -2, 2, Fraction(-1, 2), Fraction(1, 2)):
        if len(poly) < 2:
            return
        y = nf._q(value)
        if poly(y).is_zero():
            yield Real(value)
            factor = nf.QPOLY([-y, b.QQ(1)])
            while len(poly) > 1 and poly(y).is_zero():
                poly = poly.divexact(factor)
    yield from _root_list(poly)


def sections(projection, *, paired=False):
    """Yield output sections. paired requires the antipodal resultant proof.

    In paired mode a negative root has a positive partner and infinity
    has a zero partner. This symmetry need not hold for arbitrary minors.
    """
    if not projection or not any(projection):
        raise ValueError('Projection polynomial must be nonzero')
    if not paired:
        yield _INF
    for root in _affine_roots(projection):
        if not paired or root.sign() >= 0:
            yield Real(1), root


class _Fiber:
    """Specialize the second variable in Q or Q[Y]/minpoly(selected Y)."""

    def __init__(self, forms, y):
        self.forms = forms
        self.field = None
        self.y = None
        self.K, self.P = b.QQ, nf.QPOLY
        if y[0]:
            raw = s._qq(y[1]._v)
            if b.libflint.qqbar_is_rational(raw._ref):
                self.y = b.QQ(raw)
            else:
                self.field = nf.SelectedNumberField(raw)
                self.K, self.P = self.field.K, self.field.P
                self.y = self.field.generator
        self.cache = {}

    def coefficient(self, row):
        if self.y is None:
            return b.QQ(_integer(row[-1]))
        if self.y.is_zero():
            return self.K(_integer(row[0]))
        if not any(row):
            return self.K(0)
        return self.K(nf.QPOLY(_integers(row))(self.y))

    def poly(self, name):
        if name not in self.cache:
            self.cache[name] = self.P([self.coefficient(row) for row in self.forms[name]])
        return self.cache[name]

    def sign(self, x):
        if self.field is not None:
            return self.field.sign(x)
        return 0 if x.is_zero() else (1 if x > 0 else -1)

    def scalar(self, x):
        if self.field is not None:
            return self.field.selected_scalar(x)
        return Real._from_raw(b.AA(x), checked=True)

    def infinity_sign(self, name):
        return self.sign(self.coefficient(self.forms[name][-1]))

    def _query(self, g, h):
        # Signed remainders for the Cauchy index of g' h/g. At a
        # simple root r the principal part is h(r)/(t-r). A common
        # factor contributes zero, as required for equality tests.
        seq = [g]
        r = (g.derivative() * h) % g
        while len(r):
            lead = r[len(r) - 1]
            r = r / (lead if self.sign(lead) > 0 else -lead)
            seq.append(r)
            r = -(seq[-2] % r)
        return seq

    def _variation(self, seq, x):
        return nf._variations([self.sign(poly(x)) for poly in seq])

    def roots(self, g):
        """Yield a scalar constructor and exact sign oracle per common root.

        The norm may include roots from other embeddings. Count in our
        selected real embedding before requesting any sign or accepting.
        """
        if len(g) < 2:
            return
        g = g.divexact(g.gcd(g.derivative())).monic()
        if len(g) == 2:
            t = -g[0]
            yield lambda: self.scalar(t), lambda name: self.sign(self.poly(name)(t))
            return
        norm = g if self.field is None else nf._norm_polynomial(
            self.field, [self.field.coefficients(c) for c in g])
        candidates, intervals, _ = nf._isolate_norm_roots(norm)
        queries = {None: self._query(g, self.P([1]))}
        for candidate, (lo, hi) in zip(candidates, intervals):
            left, right = self.K(nf._q(lo)), self.K(nf._q(hi))

            def sign(name, left=left, right=right):
                if name not in queries:
                    queries[name] = self._query(g, self.poly(name) % g)
                seq = queries[name]
                return self._variation(seq, left) - self._variation(seq, right)

            count = sign(None)
            if count == 1:
                yield lambda c=candidate: Real._from_raw(c, checked=True), sign
            elif count != 0:
                raise ArithmeticError('Norm isolator failed selected-root count')


def _physical(sign):
    return sign('q') > 0 and sign('P0') * sign('P1') <= 0


def _accept(sign):
    return sign('B') == 0 and sign('Z') == 0 and _physical(sign)


def check(forms, t_pair, y_pair):
    """Independent direct substitution for small cases, including endpoints."""
    t = _canonical(t_pair)
    fiber = _Fiber(forms, _canonical(y_pair))
    if not t[0]:
        return _accept(fiber.infinity_sign)

    def sign(name):
        coeffs = [fiber.scalar(c) for c in fiber.poly(name)]
        return s.polynomial_value(coeffs, t[1]).sign() if coeffs else 0

    return _accept(sign)


def _solve_section(forms, y, stats):
    fiber = _Fiber(forms, y)
    stats['candidates'] += 1
    if _accept(fiber.infinity_sign):
        stats['branch'] = 'infinity'
        return _INF
    B, Z = fiber.poly('B'), fiber.poly('Z')
    if len(B):
        g = B.gcd(Z)
        branch = 'B'
    elif len(Z):
        g = Z
        branch = 'Z'
    else:
        # If P0 has no real projective zero, P0*P1 has constant sign
        # (q>0 on B=0 and Z=P0^2-q*P1^2 up to positive rescalings).
        g = fiber.poly('P0')
        branch = 'P0'
    for scalar, sign in fiber.roots(g):
        stats['candidates'] += 1
        if _physical(sign):
            stats['branch'] = branch
            return Real(1), scalar()
    # Infinity already tested the constant-sign case, including P0 = 0.
    return None


def solve_section(forms, y_pair):
    """Return a projective input pair or None when this output fails."""
    return _solve_section(forms, _canonical(y_pair), {'candidates': 0})


def _validate_forms(forms):
    for name in _NAMES:
        f = forms[name]
        if not f or not f[0] or any(len(row) != len(f[0]) for row in f):
            raise ValueError(f'{name} must be a nonempty rectangular coefficient array')
        if any(type(c) is not int for row in f for c in row):
            raise TypeError(f'{name} must use integer coefficients')


def solve(forms, projection, *, paired=False):
    """Return (input_pair, output_pair, stats) on a valid Appendix B chart.

    A None projection means B vanishes on the entire product. Then
    t=0 fixes the input axis e and we interchange the two sets of variables.
    """
    _validate_forms(forms)
    stats = dict(sections=0, paired=paired, projection_degree=None, candidates=0)
    if projection is None:
        if any(any(row) for row in forms['B']):
            raise ValueError('The fixed-axis shortcut requires B identically zero')
        transposed = {k: list(zip(*forms[k])) for k in _NAMES}
        y = _solve_section(transposed, _ZERO, stats)
        stats.update(sections=stats['candidates'], section_bound=max(
            len(forms['Z'][0]), len(forms['P0'][0])), fixed_axis=True)
        if y is not None:
            return _ZERO, y, stats
    else:
        if any(type(c) is not int for c in projection):
            raise TypeError('Projection must have integer coefficients')
        degree = max((j for j, c in enumerate(projection) if c), default=-1)
        stats.update(projection_degree=degree, section_bound=degree + 1, fixed_axis=False)
        for y in sections(projection, paired=paired):
            stats['sections'] += 1
            t = _solve_section(forms, y, stats)
            if t is not None:
                return t, y, stats
    raise ArithmeticError('No physical section. Check the chart, forms and projection.')


def solve_quotient(forms, psi, *, homogeneous_degree=648):
    """Solve the degree-648 projective quotient in z = Y - 1/Y.

    Use only with an antipodally invariant feasibility condition and the
    corresponding nonzero quotient polynomial, or None if B is zero.
    Each finite z has exactly one positive lift. The second lift -1/Y
    gives the same feasibility. z=infinity lifts to Y=0 and infinity.
    """
    if psi is None:
        return solve(forms, None)
    _validate_forms(forms)
    if any(type(c) is not int for c in psi):
        raise TypeError('Quotient projection must have integer coefficients')
    degree = max((j for j, c in enumerate(psi) if c), default=-1)
    if not 0 <= degree <= homogeneous_degree:
        raise ValueError('Quotient projection must be nonzero of degree at most 648')
    endpoint = degree < homogeneous_degree
    stats = dict(sections=0, paired=True, projection_degree=degree, candidates=0,
                 section_bound=degree + int(endpoint), fixed_axis=False,
                 quotient=True, endpoint_tested=endpoint)

    def lifts():
        if endpoint:
            yield _ZERO
        for z in _affine_roots(psi):
            yield Real(1), (z + s.sqrt(z*z + 4)) / 2

    for y in lifts():
        stats['sections'] += 1
        t = _solve_section(forms, y, stats)
        if t is not None:
            return t, y, stats
    raise ArithmeticError('No physical quotient section. Check the chart and projection.')
