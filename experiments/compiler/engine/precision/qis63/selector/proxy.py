"""Full-grid SU(8) proxy in §6.1 of Finite Algebraic Selection.

The oracle premise is ||target - U||_op <= radius for some U in SU(8).
Positive radii require independent justification. With radius zero the exact
special-unitary identity is checked, including on the direct-input path.
No truncation is performed after rounding to the p+44 grid.
"""
from fractions import Fraction
from math import prod

from author_qis.integer_io import fraction_text, fraction_value
from research_qis.certify import decode_matrix, encode_matrix, sqrt_upper
from selector.perturb import (_G, _adjoint, _det, _integer_form, _inverse, _linear,
                              _multiply, _rational_form, _reduce, _unitary)


def as_target(P):
    """Encode a rational matrix as canonical v1 real/imaginary numerator lists."""
    U, d = _integer_form(P)
    return encode_matrix(([[a for a, _ in row] for row in U],
                          [[b for _, b in row] for row in U], d))


def _height(U, d):
    return max(d.bit_length(), *(x.bit_length() for row in U for z in row for x in z))


def _input(target, p, radius):
    if type(p) is not int or p < 1:
        raise ValueError("p must be a positive integer")
    radius = fraction_value(radius)
    if not 0 <= radius <= Fraction(1, 1 << (p+37)):
        raise ValueError("oracle radius must lie in [0, 2^(-p-37)]")
    re, im, d = decode_matrix(target)
    U = [[_G(a, b) for a, b in zip(r, s)] for r, s in zip(re, im)]
    if not radius:
        _unitary(U, d, special=True)
    height = _height(U, d)
    S = 1 << (p+44)
    # Fraction.__round__ is exact, nearest with ties to even.
    A = [[_G(round(Fraction(a*S, d)), round(Fraction(b*S, d))) for a, b in row]
         for row in U]
    direct = not radius and height <= 16*(p+44)
    return U, d, radius, height, A, S, direct


def _chart(A, S):
    """Integer matrix S I + D_s A and the eight principal determinant tests."""
    rows, signs, tests = [], [], []
    for i, row in enumerate(A):
        candidates = []
        for sign in (1, -1):
            new = [sign*z + (S if j == i else 0) for j, z in enumerate(row)]
            det = _det([r[:i+1] for r in rows+[new]])
            candidates.append((det.norm2(), sign, new))
        # Positive sign on ties. The average of the determinants is
        # S times the preceding determinant by linearity in the new row.
        score, sign, new = max(candidates, key=lambda c: c[0])
        test = Fraction(score, S**(2*(i+1)))
        if test < 1:
            raise ArithmeticError("principal determinant bound failed")
        rows.append(new)
        signs.append(sign)
        tests.append(fraction_text(test))
    return rows, signs, tests


def _cayley(chart, S, signs):
    """Return a reduced (numerator matrix, denominator) pair in SU(8)."""
    # Write M = S I + D_s A. For C=I-2S M^(-1), the full-grid
    # anti-Hermitian part is H=S[(M*)^(-1)-M^(-1)]. Factoring
    # Z=M*(I-H)M=M*M+S(M*-M) avoids the large intermediate entries of
    # a second rational inverse. Thus (I-H)^(-1) = M Z^(-1) M*.
    adj = _adjoint(chart)
    Z = [[g+S*(a-b) for g, a, b in zip(row, r, s)]
         for row, r, s in zip(_multiply(adj, chart), adj, chart)]
    N, d = _inverse(Z)
    Y = _multiply(_multiply(chart, N), adj)
    U = [[sign*z for z in row] for sign, row in zip(signs, _linear(Y, 2, -d))]
    # det(P') = prod(signs) * conj(det Z) / det Z. Correct its last column.
    z = _det(Z)
    w, k = prod(signs)*z*z, z.norm2()
    U = [[x*(k if j < 7 else w) for j, x in enumerate(row)] for row in U]
    return _reduce(U, d*k)


def _distance2(X, d, Y, h):
    return Fraction(sum((h*x-d*y).norm2() for r, s in zip(X, Y) for x, y in zip(r, s)),
                    (d*h)**2)


def _evidence(p, source, V, den, signs, tests):
    U, d, radius, height, A, S, direct = source
    _unitary(V, den, special=True)
    if direct and (U != V or d != den):
        raise ValueError("direct proxy must equal the reduced exact input")
    rounding2 = _distance2(A, S, U, d)
    if rounding2 > Fraction(32, S*S):
        raise ArithmeticError("nearest grid rounding bound failed")
    grid2 = _distance2(V, den, A, S)
    # For n=8, ||R-U||_F <= sqrt(8)*radius <= 3*radius. Rounding
    # upward at p+80 bits preserves the strict slack in (6.3).
    reply = Fraction(0) if direct else (sqrt_upper(grid2, p+80)
                                       + sqrt_upper(rounding2, p+80))
    upper = reply+3*radius
    bound = Fraction(1, 1 << (p+12))
    if upper >= bound:
        raise ValueError("proxy fails the strict Frobenius bound eta/4096")
    return {
        "method": "exact" if direct else "cayley",
        "grid_bits": p+44, "input_bits": height, "proxy_bits": _height(V, den),
        "input_error": fraction_text(radius),
        "chart_signs": signs, "chart_determinant_squared_tests": tests,
        "reply_to_grid_frobenius_squared": fraction_text(rounding2),
        "proxy_to_grid_frobenius_squared": fraction_text(grid2),
        "proxy_to_target_frobenius_upper": fraction_text(upper),
        "proxy_to_target_operator_upper": fraction_text(reply+radius),
        "theorem_proxy_bound": fraction_text(bound),
    }


def proxy(target, p, radius=0):
    """Return (rational P, JSON evidence) with ||P-U||_F < 2^(-p-12).

    The input is a v1 rational target dictionary. Positive radius gives a
    conditional statement under the oracle premise documented above.
    """
    source = _input(target, p, radius)
    U, d, _, _, A, S, direct = source
    if direct:
        V, den, signs, tests = U, d, [], []
    else:
        chart, signs, tests = _chart(A, S)
        V, den = _cayley(chart, S, signs)
    info = _evidence(p, source, V, den, signs, tests)
    return _rational_form(V, den), info


def verify_proxy(target, p, P, info, radius=0):
    """Verify grid distances and SU(8) directly, without a second Cayley solve.

    This verifies the postcondition, not uniqueness of the construction.
    Invalid inputs or evidence raise an exception. Never take the oracle
    radius from untrusted evidence.
    """
    source = _input(target, p, radius)
    _, _, _, _, A, S, direct = source
    signs, tests = ([], []) if direct else _chart(A, S)[1:]
    V, den = _integer_form(P)
    expected = _evidence(p, source, V, den, signs, tests)
    if info != expected:
        raise ValueError("proxy evidence differs from the recomputed values")
    return True
