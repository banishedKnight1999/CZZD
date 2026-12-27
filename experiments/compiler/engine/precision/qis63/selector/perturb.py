"""Regularization for Sections 4 and 5 of Finite Algebraic Selection.

The external representation is an 8×8 array of (real, imag) rational pairs.
Internally we clear a common denominator. A zero residue never rejects a
candidate without an exact test. V belongs to U(8), so remove its determinant
phase after selecting axes. Every reported nonzero residue is a proof of
nonvanishing over the rationals. Acceptance always requires all four tests.
"""
from __future__ import annotations

from fractions import Fraction
from math import factorial, gcd, lcm

# Split primes and chosen square roots of -1. The first reproduces the
# manuscript. Further ones avoid expensive exact fallbacks on unlucky residues.
_MODULI = ((1009, 469), (1013, 45), (65537, 256))
_PHASES = ((1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1),
           (3, 4, 5), (3, -4, 5), (-3, 4, 5), (-3, -4, 5), (5, 12, 13))
MAX_STEPS = 20481
STEP_GUARD = 27


class _G(tuple):
    """Gaussian integer, with exact division for fraction-free elimination."""
    __slots__ = ()

    def __new__(cls, a=0, b=0):
        return tuple.__new__(cls, (a, b))

    def __bool__(self):
        return bool(self[0] or self[1])

    def __neg__(self):
        return _G(-self[0], -self[1])

    def __add__(self, b):
        if isinstance(b, int):
            return _G(self[0] + b, self[1])
        return _G(self[0] + b[0], self[1] + b[1])

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        a, c = self
        if isinstance(b, int):
            return _G(a * b, c * b)
        return _G(a * b[0] - c * b[1], a * b[1] + c * b[0])

    __rmul__ = __mul__

    def conj(self):
        return _G(self[0], -self[1])

    def norm2(self):
        return self[0] ** 2 + self[1] ** 2

    def __floordiv__(self, b):
        if isinstance(b, int):
            u, v = self
            d = b
        else:
            u, v = self * b.conj()
            d = b.norm2()
        a, r = divmod(u, d)
        c, s = divmod(v, d)
        if r or s:
            raise ArithmeticError("inexact division in Gaussian elimination")
        return _G(a, c)


def _integer_form(V):
    if len(V) != 8 or any(len(row) != 8 for row in V):
        raise ValueError("expected an 8×8 matrix")
    if any(not isinstance(x, (int, Fraction)) for row in V for z in row for x in z):
        raise TypeError("expected rational (real, imag) pairs")
    d = lcm(*(x.denominator for row in V for z in row for x in z))
    return [[_G(int(a*d), int(b*d)) for a, b in row] for row in V], d


def _rational_form(U, d):
    return [[(Fraction(a, d), Fraction(b, d)) for a, b in row] for row in U]


def _reduce(U, d):
    c = gcd(d, *(x for row in U for z in row for x in z))
    if c > 1:
        return [[z // c for z in row] for row in U], d // c
    return U, d


def _adjoint(U):
    return [[v.conj() for v in col] for col in zip(*U)]


def _multiply(U, V):
    cols = list(zip(*V))
    return [[sum(a*b for a, b in zip(row, col)) for col in cols] for row in U]


def _linear(U, a, b):
    """a U + b I."""
    return [[a*z + (b if i == j else 0) for j, z in enumerate(row)]
            for i, row in enumerate(U)]


def _det(A, mod=0):
    """Row pivoting, either over F_mod or Bareiss over Z[i]."""
    n = len(A)
    M = [[x % mod for x in row] for row in A] if mod else [row[:] for row in A]
    sign, prev = 1, 1
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j]), None)
        if k is None:
            return 0 if mod else A[0][0]*0
        if j != k:
            M[j], M[k] = M[k], M[j]
            sign = -sign
        v = M[j][j]
        if mod:
            iv = pow(v, -1, mod)
            sign = sign * v % mod
        for i in range(j+1, n):
            q = M[i][j]
            if mod:
                scale = q * iv % mod
                for k in range(j+1, n):
                    M[i][k] = (M[i][k] - scale * M[j][k]) % mod
            else:
                for k in range(j+1, n):
                    M[i][k] = (v*M[i][k] - q*M[j][k]) // prev
        prev = v
    return sign % mod if mod else sign * prev


def _inverse(A):
    """Return N, d with A^(-1) = N/d, d positive, or None if singular."""
    n = len(A)
    M = [row[:] + [_G(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    prev = 1
    for j in range(n):
        k = next((k for k in range(j, n) if M[k][j]), None)
        if k is None:
            return None
        M[j], M[k] = M[k], M[j]
        v = M[j][j]
        for i in range(n):
            if i == j:
                continue
            q = M[i][j]
            for k in range(j+1, 2*n):
                M[i][k] = (v*M[i][k] - q*M[j][k]) // prev
        prev = v
    return _reduce([[x * prev.conj() for x in row[n:]] for row in M], prev.norm2())


def _unitary(U, d, special=False):
    product = _multiply(U, _adjoint(U))
    if any(z != _G(d*d if i == j else 0) for i, row in enumerate(product)
           for j, z in enumerate(row)):
        raise ValueError("input is not exactly unitary")
    if special and _det(U) != _G(d**8):
        raise ValueError("input does not have determinant one")


def _anchor():
    i = _G(0, 1)
    u = _G(1)
    vectors = ((-i, -i, u, i, -i, -i, i, -i), (i, -u, -u, i, -u, u, i, -u),
               (i, u, u, i, -i, u, i, -i), (i, -u, -i, -i, i, u, u, u))
    U = [[_G(int(a == b)) for b in range(8)] for a in range(8)]
    for v in vectors:
        H = [[4*int(a == b) - v[a]*v[b].conj() for b in range(8)] for a in range(8)]
        U = _multiply(H, U)
    return _reduce(U, 4**4)


def anchor():
    """Product of four rational Householder reflections from bad_anchor.py."""
    return _rational_form(*_anchor())


def _interpolate(values, mod):
    # Newton expansion on the nonnegative integers. In Z[i][x], k! divides
    # every k-th forward difference at zero.
    c = [0 if mod else values[0]*0 for _ in values]
    base = [1]
    for k in range(len(c)):
        a = (values[0] * pow(factorial(k), -1, mod) % mod
             if mod else values[0] // factorial(k))
        for j, b in enumerate(base):
            c[j] += a*b
        values = [y-x for x, y in zip(values, values[1:])]
        base = [x-k*y for x, y in zip([0]+base, base+[0])]
    return [x % mod for x in c] if mod else c


def _rows(coeff, n, zero):
    return [[zero]*j + coeff + [zero]*(n-1-j) for j in range(n)]


def _resultant(U, mod):
    """Homogeneous Sylvester determinant, using all ten coefficients per minor."""
    zero = 0 if mod else _G()

    def quartic(y):
        return _interpolate([_det([
            [U[i][j] + y*U[i+4][j] + t*(U[i][j+4] + y*U[i+4][j+4])
             for j in range(4)] for i in range(4)], mod) for t in range(5)], mod)

    # Rows indexed by powers of the input spinor coordinate.
    f = [_interpolate(list(r), mod) for r in zip(*(quartic(y) for y in range(5)))]

    def minors(z):
        S = [(a+e)*(z*z+2) + (d-b)*z + 2*c for a, b, c, d, e in f]
        D = [(e-a)*z + b+d for a, b, c, d, e in f]
        M = _rows(S, 3, zero) + _rows(D, 3, zero)
        return [_det([r[:j]+r[j+1:] for r in M], mod) for j in (0, 6)]

    m0, m6 = [_interpolate(list(r), mod) for r in zip(*(minors(z) for z in range(10)))]
    return _det(_rows(m0, 9, zero) + _rows(m6, 9, zero), mod)


def _transfer_det(U):
    # Numerator with common denominator (8 d^2)^2. Trace is real by Hermiticity.
    def trace(x, y):
        return sum((U[i ^ y][j ^ x] * U[i][j].conj())[0] *
                   (-1 if (not x and j >= 4) ^ (not y and i >= 4) else 1)
                   for i in range(8) for j in range(8))
    return trace(4, 4)*trace(0, 0) - trace(4, 0)*trace(0, 4)


def _certificate(U, d, exact=False):
    t = _transfer_det(U)
    if not t:
        return None
    if not exact:
        for prime, imag in _MODULI:
            if not (d % prime and t % prime):
                continue
            inv = pow(d, -1, prime)
            U0 = [[(a + b*imag)*inv % prime for a, b in row] for row in U]
            r = _resultant(U0, prime)
            if r:
                return {"method": "mod", "prime": prime, "i": imag,
                        "resultant": r, "transfer_det": t * pow(8*d*d, -2, prime) % prime}
    r = _resultant(U, 0)
    if not r:
        return None
    # Homogeneous degrees give the omitted denominators d^432 and 64 d^4.
    # Hex encoding avoids Python's limit on decimal integer conversion.
    return {"method": "integer", "denominator_hex": hex(d),
            "resultant_num_hex": [hex(x) for x in r], "transfer_det_num_hex": hex(t)}


def b1_certificate(V, *, exact=False):
    """B1 witness for V, or None. Set exact=True to bypass modular acceleration."""
    U, d = _integer_form(V)
    return _certificate(U, d, exact)


def _choose_phase(P, d):
    A, h = _anchor()
    W0 = _multiply(_adjoint(P), A)
    for a, b, c in _PHASES:
        W, den = _reduce(_linear(W0, _G(a, b), 0), c*d*h)
        inv = _inverse(_linear(W, 1, den))
        if inv is None:
            continue
        N, q = inv
        # B = I - 2(W/den + I)^(-1).
        B = _linear(N, -2*den, q)
        if sum(z.norm2() for row in B for z in row) < (64*q)**2:
            return W, den, [a, b, c]
    raise ArithmeticError("phase separation bound failed")


def _cubic_resultant(B, K_e, K_h, mod=0):
    """Evaluate the homogeneous 3 x 72 resultant via one cubic quotient.

    B is ascending in t=a/b at output [1:0]. If the top coefficient
    vanishes, swap a,b. Delta_B already guarantees an available chart in
    characteristic zero. Swapping contributes (-1)^(3*72) = 1.
    """
    from selector.forms import Rad, marker, polar
    if not B[3]:
        if not B[0]:
            return 0
        B, K_e, K_h = B[::-1], K_h, K_e
    ell = B[3]

    # u = ell*t gives a monic cubic u^3 + c2*u^2 + c1*u + c0.
    c0, c1, c2 = B[0]*ell*ell, B[1]*ell, B[2]
    if mod:
        c0, c1, c2 = c0 % mod, c1 % mod, c2 % mod

    class Cubic:
        __slots__ = ('a', 'b', 'c')

        def __init__(self, a, b=0, c=0):
            if mod:
                a, b, c = a % mod, b % mod, c % mod
            self.a, self.b, self.c = a, b, c

        def __neg__(self):
            return Cubic(-self.a, -self.b, -self.c)

        def __add__(self, other):
            if isinstance(other, int):
                return Cubic(self.a + other, self.b, self.c)
            return Cubic(self.a+other.a, self.b+other.b, self.c+other.c)

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-other)

        def __mul__(self, other):
            a, b, c = self.a, self.b, self.c
            if isinstance(other, int):
                return Cubic(a*other, b*other, c*other)
            x, y, z = other.a, other.b, other.c
            u4 = c*z
            u3 = b*z+c*y-c2*u4
            return Cubic(a*x-c0*u3, b*x+a*y-c0*u4-c1*u3,
                         c*x+b*y+a*z-c1*u4-c2*u3)

        __rmul__ = __mul__

    # Multiply K(u/ell,1) by ell. Each P0^2-q*P1^2 term is homogeneous
    # of degree 72. The norm in the cubic algebra is ell^216 times
    # the product at the three original roots, counted with multiplicity.
    K = [[tuple(Cubic(ell*h, e) for e, h in zip(x, y)) for x, y in zip(r, s)]
         for r, s in zip(K_e, K_h)]
    q, L0 = polar(K)
    L = [[tuple(Rad(a, b, q) for a, b in zip(z, w)) for z, w in zip(r, s)]
         for r, s in zip(L0, K)]
    F = marker(L)
    Z = F.a*F.a - q*(F.b*F.b)
    u = Cubic(0, 1)
    M = [[x.a, x.b, x.c] for x in (Z, Z*u, Z*u*u)]
    det = _det(M, mod)
    if mod:
        return det * pow(ell, -144, mod) % mod
    quotient, residue = divmod(det, ell**144)
    if residue:
        raise ArithmeticError("inexact cubic norm scaling")
    return quotient


def _extra_tests(U, d, mod=0):
    """Return both extra determinants. In the modular case, undo all scales.

    The input U is d times the unitary. Write D=8*d^2. Our e, h are
    D^2 e, D h respectively. The observable has another factor d^2.
    When mod>0 keep the Gaussian pair representation through conjugation.
    In particular, conjugation is never applied to a single field residue.
    """
    from selector.forms import _block, cross, moment
    if mod:
        U = [[_G(a % mod, b % mod) for a, b in row] for row in U]
    obs = [_block(U, i) for i in range(3)]
    tx = [2*sum(M[i+4][i][0] for i in range(4)) for M in obs]
    tz = [sum(M[i][i][0]-M[i+4][i+4][0] for i in range(4)) for M in obs]
    e = cross(tx, tz)
    h = (tz[2], 0, -tz[0])
    h1 = (2*tx[2], 0, -2*tx[0])

    def block(x, y, off=False):
        # Spinor rows (1,y), (-y,1) without normalization. Crucially the
        # e-column here has no artificial factor (1+y^2).
        def cell(i, j):
            z = sum(t*((M[i+4][j]-y*M[i][j] if off else M[i][j]+y*M[i+4][j])
                       + y*(M[i+4][j+4]-y*M[i][j+4] if off
                            else M[i][j+4]+y*M[i+4][j+4])) for t, M in zip(x, obs))
            return _G(z[0] % mod, z[1] % mod) if mod else z
        return [[cell(i, j) for j in range(4)] for i in range(4)]

    be = _interpolate([moment(block(e, y)) for y in range(7)], mod)
    bh = _interpolate([moment(block([(1-y*y)*a+y*b for a, b in zip(h, h1)], y))
                       for y in range(13)], mod)
    vertical = _det(_rows(be, 12, 0)+_rows(bh, 6, 0), mod)
    if not vertical:
        return 0, None
    B = _interpolate([moment(block([a*t+b for a, b in zip(e, h)], 0))
                      for t in range(4)], mod)
    if (B[-1], B[0]) != (be[0], bh[0]):
        raise ArithmeticError("inconsistent coordinate evaluations")
    projection = _cubic_resultant(B, block(e, 0, True), block(h, 0, True), mod)
    if not mod:
        return vertical, projection
    # The pure B traces have factors (d^2 D^2)^3 and (d^2 D)^3.
    # Their resultant has weights 12 and 6. The projection has weights
    # 216 in each input coefficient. forms.polar uses 4*L and 16*q;
    # forms.marker uses 2*N, so the norm Z_* gains 2^60, cubed in Res.
    D = 8*d*d
    vertical = vertical * pow(d, -108, mod) * pow(D, -90, mod) % mod
    projection = projection * pow(2, -180, mod) * pow(d, -864, mod) * pow(D, -648, mod) % mod
    return vertical, projection


def _four(U, d, exact=False):
    b1 = _certificate(U, d, exact)
    if b1 is None:
        return {"passed": False, "b1": None, "extra": None,
                "failed": "K" if _transfer_det(U) else "T"}
    if not exact:
        for prime, _ in _MODULI:
            if d % prime:
                x, y = _extra_tests(U, d, prime)
                if x and y:
                    return {"passed": True, "b1": b1, "failed": None,
                            "extra": {"method": "mod", "prime": prime,
                                      "vertical": x, "projection": y}}
    x, y = _extra_tests(U, d)
    passed = bool(x and y)
    # Denominators of cleared determinants are d^108*(8*d^2)^90
    # and 2^180*d^864*(8*d^2)^648; see _extra_tests.
    return {"passed": passed, "b1": b1,
            "failed": None if passed else ("P" if x else "B"),
            "extra": {"method": "integer", "denominator_hex": hex(d),
                      "vertical_num_hex": hex(x),
                      "projection_num_hex": hex(y) if y is not None else None}}


def four_certificate(V, exact=False):
    """Verify a rational U(8) matrix against all four regularity conditions.

    A positive certificate can be replayed by recomputing the determinants.
    A zero in a modular image is always inconclusive and never rejects V.
    """
    U, d = _integer_form(V)
    _unitary(U, d)
    return _four(U, d, exact)


def perturb(P, p, try_origin=True):
    """Select a four-test regular V on the manuscript's rational Cayley path.

    The input is exactly SU(8). On the principal determinant branch the
    distance to P is bounded by 128*step/2^(p+27) < 2^(-p-5). The
    optional zero step is separate from the 20481 positive step budget.
    """
    if type(p) is not int or p < 1:
        raise ValueError("p must be a positive integer")
    U, d = _integer_form(P)
    _unitary(U, d, special=True)
    bits = p + STEP_GUARD

    def metadata(phase, step, cert):
        return {"phase": phase, "step": step, "step_bits": bits,
                "b1": cert["b1"], "four": cert, "tested_origin": bool(try_origin)}

    if try_origin:
        cert = _four(U, d)
        if cert["passed"]:
            return _rational_form(U, d), metadata(None, 0, cert)
    W, h, phase = _choose_phase(U, d)
    scale = 1 << bits
    for j in range(1, MAX_STEPS+1):
        # Substitute B = (W-I)/(W+I) before evaluating the path.
        # This keeps the intermediate heights small. Each step starts from U.
        A = _linear(W, scale+j, (scale-j)*h)
        C = _linear(W, scale-j, (scale+j)*h)
        inv = _inverse(C)
        if inv is None:
            raise ArithmeticError("singular denominator on skew-Hermitian Cayley path")
        N, q = inv
        V, den = _reduce(_multiply(U, _multiply(A, N)), d*q)
        cert = _four(V, den)
        if cert["passed"]:
            _unitary(V, den)
            return _rational_form(V, den), metadata(phase, j, cert)
    raise ArithmeticError("20481-step regularization bound failed")


