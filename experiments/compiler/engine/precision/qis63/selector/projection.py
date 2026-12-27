"""Exact projective elimination over Z[Y] for Appendix B.4.

Rows of A are the coefficients of a^(d-i) b^i, each row in ascending powers
of Y. Retain zero rows: row count specifies homogeneous degree, including at
infinity. Python ints are passed in hexadecimal to avoid decimal limits.
"""
from __future__ import annotations

import ctypes as ct
from itertools import combinations
from math import comb
from pathlib import Path
import sys

from author_qis import _flint_ctypes as _flint

# Reuse the strict compiler's version and ABI checks. Private function
# wrappers leave the compiler's own ctypes signatures untouched.
_lib = _flint.libflint
_Z, _U = _flint.fmpz_struct, _flint.fmpz_poly_struct
_Zp, _Up = ct.POINTER(_Z), ct.POINTER(_U)
_i, _s, _v = ct.c_int, ct.c_int64, ct.c_void_p


def _bind(symbol, result, *arguments):
    return ct.CFUNCTYPE(result, *arguments)((symbol, _lib))


_set_str = _bind('fmpz_set_str', _i, _Zp, ct.c_char_p, _i)
_get_str = _bind('fmpz_get_str', _v, _v, _i, _Zp)
_zclear = _bind('fmpz_clear', None, _Zp)
_free = _bind('flint_free', None, _v)
_init = _bind('fmpz_poly_init', None, _Up)
_clear = _bind('fmpz_poly_clear', None, _Up)
_set_coeff = _bind('fmpz_poly_set_coeff_fmpz', None, _Up, _s, _Zp)
_get_coeff = _bind('fmpz_poly_get_coeff_fmpz', None, _Zp, _Up, _s)
_add = _bind('fmpz_poly_add', None, _Up, _Up, _Up)
_sub = _bind('fmpz_poly_sub', None, _Up, _Up, _Up)
_mul = _bind('fmpz_poly_mul', None, _Up, _Up, _Up)
_pow = _bind('fmpz_poly_pow', None, _Up, _Up, ct.c_uint64)
_divides = _bind('fmpz_poly_divides', _i, _Up, _Up, _Up)
_prim = _bind('fmpz_poly_primitive_part', None, _Up, _Up)
_sf = _bind('fmpz_poly_squarefree_part', None, _Up, _Up)


class _Poly:
    """Small ownership wrapper for the FLINT operations used below."""
    __slots__ = ('v',)

    def __init__(self, coeffs=()):
        self.v = _U()
        _init(self.v)
        if coeffs:
            z = _Z()
            try:
                for j, n in enumerate(coeffs):
                    if not isinstance(n, int):
                        raise TypeError('projection requires integer coefficients')
                    if not n:
                        continue
                    if _set_str(z, format(n, 'x').encode('ascii'), 16):
                        raise ValueError('FLINT integer import')
                    _set_coeff(self.v, j, z)
            finally:
                _zclear(z)

    def __del__(self, clear=_clear):
        clear(self.v)

    def __bool__(self):
        return self.v.length != 0

    @property
    def degree(self):
        return self.v.length - 1

    def coeffs(self):
        result, z = [], _Z()
        try:
            for j in range(self.v.length):
                _get_coeff(z, self.v, j)
                raw = _get_str(None, 16, z)
                try:
                    result.append(int(ct.string_at(raw), 16))
                finally:
                    _free(raw)
        finally:
            _zclear(z)
        return result

    def __add__(self, other):
        z = _Poly()
        _add(z.v, self.v, other.v)
        return z

    def __sub__(self, other):
        z = _Poly()
        _sub(z.v, self.v, other.v)
        return z

    def __mul__(self, other):
        z = _Poly()
        _mul(z.v, self.v, other.v)
        return z

    def __pow__(self, k):
        if k < 0:
            raise ValueError('negative exponent')
        z = _Poly()
        _pow(z.v, self.v, k)
        return z

    def quotient(self, other):
        if not other:
            raise ZeroDivisionError
        z = _Poly()
        if _divides(z.v, self.v, other.v):
            return z
        return None

    def exact(self, other):
        z = self.quotient(other)
        if z is None:
            raise ArithmeticError('non-exact projection division')
        return z

    def primitive(self):
        z = _Poly()
        _prim(z.v, self.v)
        return z

    def squarefree(self):
        z = _Poly()
        _sf(z.v, self.v)
        return z


def _constant(c):
    return _Poly([c])


def _axis_swap(A, k):
    """Use old (a,b)=(t,1+k*t) with new (1,t), keeping homogeneous degree."""
    if k == 0:
        return A[::-1]
    d = len(A) - 1
    out = [_Poly() for _ in A]
    for j, v in enumerate(A):
        for h in range(j + 1):
            out[d-j+h] = out[d-j+h] + _constant(comb(j, h) * k**h) * v
    return out


def _chart(B):
    """Choose the lower-degree nonzero leading coefficient if available."""
    if B[0] and (not B[3] or B[0].degree < B[3].degree):
        return 0
    if B[3]:
        return None
    for k in (1, -1):
        if _axis_swap(B, k)[3]:
            return k
    raise ArithmeticError('four distinct roots of a nonzero binary cubic')


def _unweight(A, powers):
    """If possible, absorb (1+Y^2) multiplying e into the a-coordinate."""
    reduced = []
    for v, power in zip(A, reversed(powers[:len(A)])):
        q = v.quotient(power)
        if q is None:
            return None
        reduced.append(q)
    return reduced


def _prepare(arrays):
    polys = [[_Poly(row) for row in array] for array in arrays]
    if len(polys[0]) != 4:
        raise ValueError('B must be padded as a homogeneous cubic')
    if not any(polys[0]):
        return None, False, None
    powers = [_constant(1)]
    norm = _Poly([1, 0, 1])
    for _ in range(1, max(map(len, polys))):
        powers.append(powers[-1]*norm)
    reduced = [_unweight(A, powers) for A in polys]
    unweighted = all(A is not None for A in reduced)
    if unweighted:
        polys = reduced
    k = _chart(polys[0])
    if k is not None:
        polys = [_axis_swap(A, k) for A in polys]
    return polys, unweighted, k


def _mul_matrix(B, A):
    """Columns of ell^d A(C), where C multiplies by t modulo cubic B."""
    b0, b1, b2, ell = B
    r0, r1, r2, s = A[-1], _Poly(), _Poly(), _constant(1)
    for coefficient in reversed(A[:-1]):
        s = ell * s
        r0, r1, r2 = (coefficient*s - b0*r2, ell*r0 - b1*r2,
                      ell*r1 - b2*r2)
    columns = [(r0, r1, r2)]
    for _ in range(2):
        # No new denominator: column j is ell^d A(C) e_j.
        c = r2.exact(ell)
        r0, r1, r2 = (_Poly()-b0*c, r0-b1*c, r1-b2*c)
        columns.append((r0, r1, r2))
    return columns


def _rank_minor(B, A):
    """Return generic rank and a maximal minor up to powers of ell."""
    m = _mul_matrix(B, A)
    (a, b, c), (d, e, f), (g, h, i) = m
    p, q, r = e*i-f*h, d*i-f*g, d*h-e*g
    det = a*p-b*q+c*r
    if det:
        # det = ell^(3d) prod A(t_i) = ell^(2d) Res_hom(B,A),
        # also for repeated t_i and when deg_t(A) drops below d.
        return 3, det.exact(B[3] ** (2*(len(A)-1)))
    for v in (p, q, r):
        if v:
            return 2, v
    for u, v in ((0, 1), (0, 2)):
        for j, k in combinations(range(3), 2):
            w = m[u][j]*m[v][k] - m[u][k]*m[v][j]
            if w:
                return 2, w
    for col in m:
        for v in col:
            if v:
                return 1, v
    return 0, _constant(1)


def _remove_norm(A):
    """Remove powers of the positive polynomial 1+Y^2 in logarithmic passes."""
    norm = _Poly([1, 0, 1])
    powers, exponent = [], 0
    while norm.degree <= A.degree:
        powers.append(norm)
        norm = norm * norm
    for k in reversed(range(len(powers))):
        q = A.quotient(powers[k])
        if q is not None:
            A = q
            exponent += 1 << k
    return A, exponent


def raw_resultant(B, Z):
    """Res_t(B(1,t), Z(1,t)) with specified homogeneous degrees.

    Return ascending coefficients, preserving sign and content across calls.
    All internal changes of input coordinates are exactly reversed by the
    determinant weight 3 * deg_t(Z).
    """
    arrays, unweighted, k = _prepare([B, Z])
    if arrays is None:
        return [0]
    rank, res = _rank_minor(*arrays)
    if rank != 3:
        return [0]
    weight = 3 * (len(Z)-1)
    if k is not None and weight % 2:
        res = _Poly() - res
    if unweighted:
        res = res * (_Poly([1, 0, 1]) ** weight)
    return res.coeffs()


def normalize_projection(coefficients, *, squarefree=False):
    """Remove content and 1+Y² factors. Preserve all real affine roots."""
    v = _Poly(coefficients)
    if not v:
        return [0]
    v, _ = _remove_norm(v)
    return (v.squarefree() if squarefree else v.primitive()).coeffs()


def project(forms, *, squarefree=False):
    """Return (original forms, projected coefficients, identity, stats).

    This version also handles identically zero resultants by the rank-drop
    argument of B.4. Chart changes are internal. Every section is evaluated
    in the original chart, including the original input at infinity.

    Compactness refinement for the rank case: feasibility is constant on
    each arc complementary to the real roots and output infinity. The
    feasible image is closed on the output circle (q>0 on B=0 by the
    prerequisite regularity certificate). A feasible arc therefore has
    feasible ends. This allows dropping all open-interval samples.
    """
    identity = ((1, 0), (0, 1))
    arrays, unweighted, k = _prepare([forms['B'], forms['Z'], forms['P0']])
    if arrays is None:
        return forms, None, identity, {
            'branch': 'zero_cubic', 'finite_only': False, 'degree': None,
            'ranks': {}, 'minor_degrees': {}}
    B, Z, P0 = arrays
    rank, projection = _rank_minor(B, Z)
    ranks, degrees = {'Z': rank}, {'Z': projection.degree}
    finite = rank == 3
    if not finite:
        derivative = [B[j]*_constant(j) for j in (1, 2, 3)]
        projection = projection * B[3]
        for key, A in (('dB', derivative), ('P0', P0)):
            ranks[key], minor = _rank_minor(B, A)
            degrees[key] = minor.degree
            projection = projection * minor
    raw_degree = projection.degree
    projection, exponent = _remove_norm(projection)
    projection = projection.squarefree() if squarefree else projection.primitive()
    coeffs = projection.coeffs()
    if not coeffs:
        raise ArithmeticError('zero projection despite maximal-minor test')
    stats = {
        'branch': 'resultant' if finite else 'rank_drop',
        'finite_only': finite, 'ranks': ranks, 'minor_degrees': degrees,
        'leading_direction': [0, 1] if k is None else [1, k],
        'leading_degree': B[3].degree, 'unweighted': unweighted,
        'raw_degree': raw_degree, 'removed_norm_power': exponent,
        'squarefree': bool(squarefree), 'degree': len(coeffs)-1,
        'height_bits': max(x.bit_length() for x in coeffs)}
    return forms, coeffs, identity, stats
