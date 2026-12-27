"""Exact source-ordered balanced-CSD selection (manuscript §§3--5, 13--14).

The global search stores rational coordinates and rational protected cross
matrices.  Its polar/marker decisions use outward rational intervals in (14.8),
not eigensystem residuals.  Only retained candidates are recovered over the real
algebraic numbers.  The common-path polynomial is interpolated *exactly* from
its original algebraic values; no coefficient surrogate or root tolerance is
used.  All refinement loops have the stopping conditions proved in the source.

This module deliberately does not import the older multiprecision selector.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from math import comb, isqrt, lcm
from itertools import permutations
from typing import Any, Callable, Iterable

from .exact_scalar import Real, Complex, sqrt, real_roots, is_polynomial_root, root_membership_witness
from .exact_matrix import Matrix, eye, zeros, kron, block_diag, hermitian_eigenspaces, compact_matrix


class ExactSelectionError(ArithmeticError):
    """A violated exact precondition or source identity, never numerical failure."""


def _fraction(x):
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    if hasattr(x, "as_fraction"):
        return x.as_fraction()
    return Fraction(x)


def _integer_text(n):
    """Exact decimal formatting independent of Python's display digit limit."""
    n = int(n)
    if n == 0:
        return "0"
    sign = "-" if n < 0 else ""
    n = abs(n)
    chunks = []
    while n:
        n, remainder = divmod(n, 1_000_000_000)
        chunks.append(remainder)
    return sign+str(chunks[-1])+"".join(f"{chunk:09d}" for chunk in reversed(chunks[:-1]))


def _rational_text(q):
    q = Fraction(q)
    numerator = _integer_text(q.numerator)
    return numerator if q.denominator == 1 else numerator+"/"+_integer_text(q.denominator)


def _sign(x):
    if hasattr(x, "sign"):
        return x.sign()
    return int(x > 0) - int(x < 0)


def _ceil_fraction(q):
    q = Fraction(q)
    return -((-q.numerator) // q.denominator)


def _ceil_log2_reciprocal(q):
    q = Fraction(q)
    if q <= 0:
        raise ValueError("positive rational required")
    b = max(0, q.denominator.bit_length() - q.numerator.bit_length())
    while Fraction(1, 1 << b) > q:
        b += 1
    return b


def integer_cuberoot(n: int) -> int:
    """The exact halving/Newton/correction algorithm (13.22)--(13.24)."""
    if n < 0:
        raise ValueError("nonnegative integer required")
    if n.bit_length() <= 6:
        return max(j for j in range(5) if j**3 <= n)
    k = (n.bit_length() - 1) // 6
    m = integer_cuberoot(n >> (3 * k))
    t = (m + 1) << k
    j = (2 * t**3 + n) // (3 * t * t)
    return j if j**3 <= n else j - 1


def _sqrt_floor(q: Fraction, bits: int) -> int:
    q = Fraction(q)
    if q < 0:
        raise ValueError("negative square-root argument")
    return isqrt((q.numerator << (2 * bits)) // q.denominator)


def _cuberoot_floor(q: Fraction, bits: int) -> int:
    q = Fraction(q)
    if q >= 0:
        return integer_cuberoot((q.numerator << (3 * bits)) // q.denominator)
    positive = -q
    m = integer_cuberoot((positive.numerator << (3 * bits)) // positive.denominator)
    return -m if Fraction(m**3, 1 << (3 * bits)) == positive else -m - 1


@dataclass(frozen=True)
class RationalInterval:
    """Closed directed rational interval; all elementary arithmetic is exact."""

    lo: Fraction
    hi: Fraction

    def __init__(self, lo=0, hi=None):
        lo = Fraction(lo)
        hi = lo if hi is None else Fraction(hi)
        if lo > hi:
            raise ValueError("reversed interval")
        object.__setattr__(self, "lo", lo)
        object.__setattr__(self, "hi", hi)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, RationalInterval) else RationalInterval(x)

    @property
    def width(self):
        return self.hi - self.lo

    @property
    def midpoint(self):
        return (self.lo + self.hi) / 2

    def __add__(self, other):
        other = self.coerce(other)
        return type(self)(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        candidates = (self.lo * other.lo, self.lo * other.hi,
                      self.hi * other.lo, self.hi * other.hi)
        return type(self)(min(candidates), max(candidates))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval denominator contains zero")
        return type(self)(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * self.coerce(other).reciprocal()

    def __rtruediv__(self, other):
        return self.coerce(other) / self

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise TypeError("nonnegative integer power required")
        out = type(self)(1)
        for _ in range(n):
            out = out * self
        return out

    def sqrt(self, bits):
        # A lower enclosure may be negative only if the caller separately knows
        # the exact radicand is nonnegative; use nonnegative() explicitly there.
        if self.lo < 0:
            raise ValueError("square-root interval crosses negative values")
        scale = 1 << bits
        a = _sqrt_floor(self.lo, bits)
        b = _sqrt_floor(self.hi, bits)
        if Fraction(b * b, scale * scale) != self.hi:
            b += 1
        return type(self)(Fraction(a, scale), Fraction(b, scale))

    def cuberoot(self, bits):
        scale = 1 << bits
        a = _cuberoot_floor(self.lo, bits)
        b = _cuberoot_floor(self.hi, bits)
        if Fraction(b**3, scale**3) != self.hi:
            b += 1
        return type(self)(Fraction(a, scale), Fraction(b, scale))

    def nonnegative(self):
        """Intersect with a separately proved nonnegative domain."""
        if self.hi < 0:
            raise ExactSelectionError("a proved nonnegative value has a negative enclosure")
        return type(self)(max(Fraction(0), self.lo), self.hi)

    def rounded(self, bits):
        """Round both endpoints outward to a fixed dyadic working grid."""
        scale = 1 << bits
        lower = (self.lo*scale).numerator // (self.lo*scale).denominator
        upper = _ceil_fraction(self.hi*scale)
        return type(self)(Fraction(lower, scale), Fraction(upper, scale))

    def to_json(self):
        return [_rational_text(self.lo), _rational_text(self.hi)]


@dataclass(frozen=True)
class ComplexInterval:
    real: RationalInterval
    imag: RationalInterval

    def __init__(self, re=0, im=0):
        object.__setattr__(self, "real", RationalInterval.coerce(re))
        object.__setattr__(self, "imag", RationalInterval.coerce(im))

    @staticmethod
    def coerce(x):
        if isinstance(x, ComplexInterval):
            return x
        if isinstance(x, RationalInterval):
            return ComplexInterval(x)
        if hasattr(x, "real") and hasattr(x, "imag"):
            return ComplexInterval(_fraction(x.real), _fraction(x.imag))
        return ComplexInterval(x)

    def conjugate(self):
        return type(self)(self.real, -self.imag)

    def __add__(self, other):
        other = self.coerce(other)
        return type(self)(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        return type(self)(self.real * other.real - self.imag * other.imag,
                          self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, (RationalInterval, Fraction, int)):
            return type(self)(self.real / other, self.imag / other)
        other = self.coerce(other)
        denominator = other.real**2 + other.imag**2
        return (self * other.conjugate()) / denominator

    def rounded(self, bits):
        return type(self)(self.real.rounded(bits), self.imag.rounded(bits))


def _conditioned_cubic_floor(e: int, bits: int) -> int:
    """floor(2**bits Y(e/2**bits)), using (13.17)--(13.21)."""
    scale = 1 << bits
    if not 0 <= e <= 2 * scale:
        raise ValueError("conditioned cubic requires E in [0,2]")

    def f(j):
        return e * j**3 + 3 * j*j * scale*scale - scale**4

    if bits <= 9:
        lo, hi = 0, scale
        while lo < hi:
            middle = (lo + hi + 1) // 2
            if f(middle) <= 0:
                lo = middle
            else:
                hi = middle - 1
        return lo
    k = (bits + 9) // 2
    coarse_e = e >> (bits - k)
    t = Fraction(_conditioned_cubic_floor(coarse_e, k) + 1, 1 << k)
    E = Fraction(e, scale)
    newton = t - (E*t**3 + 3*t*t - 1) / (3*E*t*t + 6*t)
    j = _ceil_fraction(newton * scale)
    candidates = [v for v in (j-2, j-1, j) if f(v) <= 0]
    if not candidates:
        raise ExactSelectionError("source conditioned-cubic correction window failed")
    answer = max(candidates)
    if f(answer + 1) <= 0:
        raise ExactSelectionError("source conditioned-cubic floor identity failed")
    return answer


def _conditioned_cubic_interval(E: RationalInterval, bits: int):
    # E -> Y(E) is decreasing.  Rounded endpoint parameters bracket E exactly.
    scale = 1 << bits
    elo = max(0, (E.lo * scale).numerator // (E.lo * scale).denominator)
    ehi = min(2*scale, _ceil_fraction(E.hi * scale))
    lower = _conditioned_cubic_floor(ehi, bits)
    upper = _conditioned_cubic_floor(elo, bits) + 1
    return RationalInterval(Fraction(lower, scale), Fraction(upper, scale))


def cubic_root_enclosures(coefficients: Iterable, bits: int):
    """All real roots of a rational degree<=3 polynomial, with multiplicities.

    Coefficients are ascending.  The exact discriminant cases and the absolute
    formulas of §13.2 are used; intervals may overlap at near collisions.  Each
    returned (interval, multiplicity) has width strictly below 2**(1-bits).
    """
    if not isinstance(bits, int) or bits < 1:
        raise ValueError("positive integer absolute precision required")
    q = [Fraction(x) for x in coefficients]
    while q and q[-1] == 0:
        q.pop()
    if not q:
        raise ValueError("zero polynomial has no finite root table")
    if len(q) > 4:
        raise ValueError("degree at most three required")
    if len(q) == 1:
        return []
    den = lcm(*(x.denominator for x in q))
    ns = [int(x * den) for x in q]
    degree = len(ns) - 1
    if degree == 1:
        return [(RationalInterval(Fraction(-ns[0], ns[1])), 1)]
    coefficient_bits = max(1, *(abs(x).bit_length() for x in ns))
    working = max(32, 2 * (bits + coefficient_bits + 24))
    target_width = Fraction(1, 1 << max(0, bits-1))
    while True:
        if degree == 2:
            c, b, a = ns
            discriminant = b*b - 4*a*c
            if discriminant < 0:
                return []
            if discriminant == 0:
                return [(RationalInterval(Fraction(-b, 2*a)), 2)]
            radical = RationalInterval(discriminant).sqrt(working)
            roots = [((-b - radical)/(2*a), 1), ((-b + radical)/(2*a), 1)]
        else:
            e, c, b, a = ns
            A = b*b - 3*a*c
            J = -2*b**3 + 9*a*b*c - 27*a*a*e
            discriminant = J*J - 4*A**3
            if discriminant >= 0:
                if A == J == 0:
                    return [(RationalInterval(Fraction(-b, 3*a)), 3)]
                radical = RationalInterval(discriminant).sqrt(working)
                y = ((J + radical)/2).cuberoot(working) + ((J-radical)/2).cuberoot(working)
                roots = [((y-b)/(3*a), 1)]
                if discriminant == 0:
                    roots.append(((-y/2-b)/(3*a), 2))
            else:
                # E=sqrt(2+|J|/A**(3/2)), Z=1+E*Y: both subscripts
                # in (13.12), rather than cube-root powers.
                if A <= 0:
                    raise ExactSelectionError("negative discriminant requires A>0")
                asqrt = RationalInterval(A).sqrt(working)
                E = (2 + RationalInterval(abs(J)) / RationalInterval(A**3).sqrt(working)).sqrt(working)
                E = RationalInterval(max(Fraction(0), E.lo), min(Fraction(2), E.hi))
                Yc = _conditioned_cubic_interval(E, working)
                Zc = 1 + E*Yc
                Zc = RationalInterval(max(Fraction(1), Zc.lo), min(Fraction(2), Zc.hi))
                radical = (12 - 3*Zc**2).nonnegative().sqrt(working)
                norm_roots = [Zc, (-Zc+radical)/2, (-Zc-radical)/2]
                multiplier = (1 if J >= 0 else -1) * asqrt
                roots = [((r*multiplier-b)/(3*a), 1) for r in norm_roots]
        if all(interval.width < target_width for interval, _ in roots):
            return sorted(roots, key=lambda item: item[0].midpoint)
        working *= 2


def _p_trim(p):
    p = list(p)
    while len(p) > 1 and _sign(p[-1]) == 0:
        p.pop()
    return p


def _p_add(p, q):
    return _p_trim([(p[j] if j < len(p) else 0) + (q[j] if j < len(q) else 0)
                    for j in range(max(len(p), len(q)))])


def _p_neg(p):
    return [-x for x in p]


def _p_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] = out[i+j] + a*b
    return _p_trim(out)


def _p_scale(p, c):
    return _p_trim([c*x for x in p])


def _p_eval(p, x):
    out = 0
    for c in reversed(p):
        out = out*x + c
    return out


def _p_derivative(p):
    return _p_trim([j*p[j] for j in range(1, len(p))] or [0])


def _edge_polynomial(ns, segment):
    c, s = (([1], [0, 1]), ([1, -1], [1]),
            ([0, -1], [1]), ([-1], [1, -1]))[segment]
    c2, s2 = _p_mul(c, c), _p_mul(s, s)
    out = [0]
    for factor, polynomial in zip(ns, (_p_mul(c2, c), _p_mul(c2, s),
                                      _p_mul(c, s2), _p_mul(s2, s))):
        out = _p_add(out, _p_scale(polynomial, factor))
    return out


def square_coordinates(xi):
    xi = Fraction(xi)
    if not 1 <= xi <= 5:
        raise ValueError("input square coordinate must lie in [1,5]")
    if xi <= 2:
        return Fraction(1), xi-1
    if xi <= 4:
        return 3-xi, Fraction(1)
    return Fraction(-1), 5-xi


def polynomial_value(ns, xi):
    c, s = square_coordinates(xi)
    return ns[0]*c**3 + ns[1]*c*c*s + ns[2]*c*s*s + ns[3]*s**3


def polynomial_one_sided_sign(ns, xi, side):
    xi = Fraction(xi)
    value = polynomial_value(ns, xi)
    if value:
        return _sign(value)
    segment = min(3, max(0, int(xi)-1-(1 if xi.denominator == 1 and side < 0 else 0)))
    p = _edge_polynomial(ns, segment)
    t = xi-(segment+1)
    for order in range(1, 4):
        p = _p_derivative(p)
        value = _p_eval(p, t)
        if value:
            return _sign(value) * side**order
    raise ExactSelectionError("nonzero chart polynomial vanished identically")


@dataclass
class RootRegion:
    lo: Fraction
    hi: Fraction
    candidate: Any = None
    reflected_from: Any = None


@dataclass
class RootTable:
    z: Fraction
    ns: tuple
    regions: list[RootRegion]
    evidence: dict = field(default_factory=dict)


def root_table(ns, z, p):
    """Literal finite cell construction (13.1)--(13.5), all signs exact."""
    if len(ns) != 4 or ns[0] == 0:
        raise ValueError("the normalized homogeneous cubic requires n0 != 0")
    depth, regions, cell_count = p+40, [], 0
    n = 1 << depth
    derivative_roots = []
    for segment in range(4):
        poly = _edge_polynomial(ns, segment)
        candidate_cells = set()
        derivative = poly
        for order in range(3):
            if len(derivative) > 1:
                for interval, multiplicity in cubic_root_enclosures(derivative, depth+4):
                    center = interval.midpoint
                    label = (n*center).numerator // (n*center).denominator
                    candidate_cells.update(k for k in (label-1, label, label+1) if 0 <= k < n)
                    derivative_roots.append(dict(segment=segment, derivative=order,
                                                 multiplicity=multiplicity, enclosure=interval.to_json()))
            derivative = _p_derivative(derivative)
        if len(candidate_cells) > 18:
            raise ExactSelectionError("source root-table candidate bound exceeded")
        cell_count += len(candidate_cells)
        derivative = _p_derivative(poly)
        for k in sorted(candidate_cells):
            left, right = Fraction(k, n), Fraction(k+1, n)
            aa, dd = n**3*_p_eval(poly, left), n**3*_p_eval(poly, right)
            ll, rr = n*n*_p_eval(derivative, left), n*n*_p_eval(derivative, right)
            controls = [3*aa, 3*aa+ll, 3*dd-rr, 3*dd]
            if min(controls) < 0 < max(controls):
                regions.append((Fraction(segment+1)+Fraction(k-1, n),
                                Fraction(segment+1)+Fraction(k+2, n)))
            for vertex, value in ((k, aa), (k+1, dd)):
                if value == 0:
                    regions.append((Fraction(segment+1)+Fraction(vertex-1, n),
                                    Fraction(segment+1)+Fraction(vertex+1, n)))
    merged = []
    for a, b in sorted((max(Fraction(1), a), min(Fraction(5), b)) for a, b in regions):
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(b, merged[-1][1]))
        else:
            merged.append((a, b))
    width = sum((b-a for a, b in merged), Fraction(0))
    if not merged or width > Fraction(27, n):
        raise ExactSelectionError("source root coverage/support-width identity failed")
    return RootTable(Fraction(z), tuple(ns), [RootRegion(a, b) for a, b in merged],
                     dict(candidate_cells=cell_count, support_width=_rational_text(width),
                          root_cover_depth=depth, roots=derivative_roots,
                          exact_integer_signs=True, formula_sections="13.1--13.3"))


def _matrix(rows, cols, function):
    return Matrix([[function(i, j) for j in range(cols)] for i in range(rows)])


def _trace(a):
    return sum((a[j, j] for j in range(min(a.rows, a.cols))), Complex(0))


def _re(x):
    return x.real if hasattr(x, "real") else Real(x)


def _conj(x):
    return x.conjugate() if hasattr(x, "conjugate") else x


def _abs2(x):
    return _re(x * _conj(x))


def squared_frobenius(a):
    return sum((_abs2(a[i, j]) for i in range(a.rows) for j in range(a.cols)), Real(0))


def _column(a, j):
    return _matrix(a.rows, 1, lambda i, _: a[i, j])


def _columns(vectors):
    return _matrix(vectors[0].rows, len(vectors), lambda i, j: vectors[j][i, 0])


def _submatrix(a, rows, cols):
    return Matrix([[a[i, j] for j in cols] for i in rows])


def _diagonal(values):
    values = list(values)
    return _matrix(len(values), len(values), lambda i, j: values[i] if i == j else 0)


def _vstack(a, b):
    if a.cols != b.cols:
        raise ValueError("incompatible vertical blocks")
    return _matrix(a.rows+b.rows, a.cols,
                   lambda i, j: a[i, j] if i < a.rows else b[i-a.rows, j])


def _vector(values):
    return Matrix([[v] for v in values])


def _dot(a, b):
    return sum((_re(a[i, 0])*_re(b[i, 0]) for i in range(a.rows)), Real(0))


def _cross(a, b):
    return _vector([a[1, 0]*b[2, 0]-a[2, 0]*b[1, 0],
                    a[2, 0]*b[0, 0]-a[0, 0]*b[2, 0],
                    a[0, 0]*b[1, 0]-a[1, 0]*b[0, 0]])


def _unit(a):
    square = _dot(a, a)
    if square.sign() <= 0:
        raise ExactSelectionError("nonzero real normalization required")
    return a * (1/sqrt(square))


I2 = eye(2)
X = Matrix([[0, 1], [1, 0]])
Y = Matrix([[0, Complex(0, -1)], [Complex(0, 1), 0]])
Z = Matrix([[1, 0], [0, -1]])
PAULI = (X, Y, Z)


def _circle_sqrt_constructor(z, *, unit_premise):
    """Signed radical root with an explicit, already established unit premise.

    a²=(1+x)/2, b²=(1-x)/2 imply a²+b²=1 and (2ab)²=y².
    The recorded sign of y gives 2ab=y; on the negative real pole the root
    is +i. These exact defining identities prove root²=z without expanding
    a compositum of already-related radical coordinates.
    """
    z = Complex(z)
    a = sqrt((1+z.real)/2)
    b = sqrt((1-z.real)/2)
    imaginary_sign = z.imag.sign()
    value = Complex(a, -b if imaginary_sign < 0 else b)
    pole = ("negative_real" if z.real.sign() < 0 else "positive_real") if imaginary_sign == 0 else None
    return value, dict(method="exact_signed_positive_radical_square_root",
                       proof_status="proved_by_constructor_identity",
                       unit_circle_premise=unit_premise,
                       input_imaginary_sign=imaginary_sign,
                       real_axis_pole=pole,
                       real_part_nonnegative=True,
                       negative_real_axis_root="positive_imaginary",
                       squared_real_radical="(1+Re(input))/2",
                       squared_imaginary_radical="(1-Re(input))/2",
                       square_identity="same sign and same square prove 2ab=Im(input)",
                       output_unit_circle_proved=True)


def circle_sqrt(z):
    """Selected root after checking an arbitrary supplied unit-circle value."""
    z = Complex(z)
    if _abs2(z) != Real(1):
        raise ValueError("unit-circle value required")
    return _circle_sqrt_constructor(z, unit_premise="exact_input_norm_identity_checked")[0]


def _compact_linked_phase_ratio(first, second, fourth_power, *, identity_witness,
                                 verify_identity=False):
    """Retain exactly first*conjugate(second) using a proved fourth power.

    This internal helper requires the source determinant cancellation proof
    supplied by the selected CSD (or its literal common-path determinants).
    It never infers equal fourth powers from an approximate comparison.
    The reference is one of four unit roots, pairwise squared distance at
    least two.  Directed rational enclosures identify a root only when the
    squared distance upper bound is below one quarter.  Precision doubles
    until this strict, separated condition holds; no midpoint is selected.
    """
    first, second, fourth_power = Complex(first), Complex(second), Complex(fourth_power)
    if not identity_witness:
        raise ValueError("an exact source fourth-power identity witness is required")
    reference = None
    if verify_identity:
        reference = first*second.conjugate()
        if reference**4 != fourth_power:
            raise ExactSelectionError("cancelled phase ratio has a false literal fourth-power premise")
    root2, proof2 = _circle_sqrt_constructor(
        fourth_power, unit_premise="source_proved_cancelled_unit_phase_fourth_power")
    root4, proof4 = _circle_sqrt_constructor(
        root2, unit_premise="preceding_exact_signed_radical_constructor")
    rotations = (Complex(1), Complex(0, 1), Complex(-1), Complex(0, -1))
    bits = 8

    def enclosure(value):
        return ComplexInterval(RationalInterval(*value.real.interval(bits)),
                               RationalInterval(*value.imag.interval(bits)))

    while True:
        reference_interval = enclosure(first)*enclosure(second).conjugate()
        root_interval = enclosure(root4)
        accepted = []
        for index, rotation in enumerate(rotations):
            candidate_interval = root_interval*rotation
            difference = reference_interval-candidate_interval
            upper = (max(abs(difference.real.lo), abs(difference.real.hi))**2
                     + max(abs(difference.imag.lo), abs(difference.imag.hi))**2)
            if upper < Fraction(1, 4):
                accepted.append((index, upper, candidate_interval))
        if len(accepted) > 1:
            raise ExactSelectionError("disjoint fourth-root identification accepted two branches")
        if accepted:
            index, upper, candidate_interval = accepted[0]
            value = root4*rotations[index]
            break
        bits *= 2
    if verify_identity:
        if value != reference:
            raise ExactSelectionError("cancelled phase ratio failed its literal source identity")
    return value, dict(
        method="source_equal_fourth_power_and_certified_four_root_identification",
        proof_status="proved_by_source_identity_and_disjoint_rational_enclosures",
        equal_fourth_power_witness=identity_witness,
        root_constructor_proofs=(proof2, proof4),
        selected_rotation_index=index, interval_bits=bits,
        root_separation_squared_lower="2",
        reference_to_selected_squared_distance_upper=_rational_text(upper),
        reference_enclosure=(reference_interval.real.to_json(), reference_interval.imag.to_json()),
        selected_enclosure=(candidate_interval.real.to_json(), candidate_interval.imag.to_json()),
        strict_identification_threshold_squared="1/4",
        midpoint_root_selection=False,
        literal_fourth_power_and_ratio_equality_checked=bool(verify_identity))


def axis_to_su2(axis):
    x, y, z = (_re(axis[j, 0]) for j in range(3))
    if x*x+y*y+z*z != Real(1):
        raise ValueError("unit real axis required")
    if z == Real(-1):
        return Matrix([[0, -1], [1, 0]])
    a = sqrt((1+z)/2)
    c = Complex(x, y)/sqrt(2*(1+z))
    return Matrix([[a, -c.conjugate()], [c, a]])


def _quat_matrix(q):
    return I2*q[0] + sum((PAULI[j]*Complex(0, q[j+1]) for j in range(3)), zeros(2, 2))


def central_matrix(circles):
    circles = [Complex(z) for z in circles]
    c = _diagonal([z.real for z in circles])
    s = _diagonal([z.imag for z in circles])
    return _matrix(8, 8, lambda i, j: c[i % 4, j % 4] if (i < 4) == (j < 4)
                   else (-s[i % 4, j % 4] if i < 4 else s[i % 4, j % 4]))


def _matrix_function_positive(a, function):
    out = zeros(a.rows, a.cols)
    for value, vectors in hermitian_eigenspaces(a):
        if value.sign() <= 0:
            raise ExactSelectionError("protected positive matrix has nonpositive eigenvalue")
        for vector in vectors:
            out = out + (vector @ vector.H)*function(value)
    return out


def exact_polar(a):
    """Selected exact algebraic unitary polar factor, preserving scalar phase."""
    if a.rows != a.cols or a.det().is_zero():
        raise ValueError("nonsingular square matrix required")
    gram = a.H @ a
    # A certified exact diagonal Gram requires no polynomial root operation.
    # This is the same positive matrix function, including repeated entries.
    if all(gram[i, j].is_zero() for i in range(a.rows) for j in range(a.cols) if i != j):
        diagonal = [gram[j, j].real for j in range(a.cols)]
        if any(value.sign() <= 0 for value in diagonal):
            raise ExactSelectionError("nonsingular Gram matrix has nonpositive diagonal")
        return a @ _diagonal([1/sqrt(value) for value in diagonal])
    return a @ _matrix_function_positive(gram, lambda x: 1/sqrt(x))


def positive_inverse_sqrt(a, *, progress=None, with_factorization=False):
    """The source principal inverse square root, with exact low-degree reduction.

    Left multiplication of (14.8) by X^(-1), with a=X^H X, gives
    a^(-1/2)=(a1*I+a3*a+u*a^2+F*d*a^(-1))/Ns.  The inverse of a is evaluated
    by its degree-three characteristic identity in the original base field.
    Only one scalar Ns division is introduced after the positive singular
    sums; there is no dense inverse over the radical coefficient extension.
    Hermiticity and positive definiteness are checked exactly.  A diagonal
    matrix is evaluated entrywise; an exactly verified quadratic matrix
    identity reduces the same principal function to degree one.  Other
    matrices use the literal (14.8) polynomial.
    """
    if a.rows != 4 or a.cols != 4 or a != a.H:
        raise ValueError("positive Hermitian 4x4 matrix required")
    notify = progress if progress is not None else lambda event: None

    def finish(numerator, factors, square, method, value=None):
        denominator = Real(1)
        for factor in factors:
            denominator *= factor
        if value is None:
            value = numerator*(1/denominator)
        if not with_factorization:
            return value
        return dict(value=value, numerator=numerator,
                    positive_scale_factors=tuple(factors), positive_scale_square=square,
                    proof=dict(method=method, positive_factors_proved_by_construction=True,
                               identity="numerator = product(positive_scale_factors) * inverse_sqrt",
                               square_identity="positive_scale_square = product(positive_scale_factors)^2"))

    if all(a[i, j].is_zero() for i in range(4) for j in range(4) if i != j):
        values = [a[j, j].real for j in range(4)]
        if any(value.sign() <= 0 for value in values):
            raise ExactSelectionError("principal inverse square root requires positive eigenvalues")
        roots = [sqrt(value) for value in values]
        value = _diagonal([1/root for root in roots])
        if not with_factorization:
            return value
        coefficients, square = [], Real(1)
        for entry in values:
            square *= entry
        for index in range(4):
            coefficient = Real(1)
            for other in range(4):
                if other != index:
                    coefficient *= roots[other]
            coefficients.append(coefficient)
        return finish(_diagonal(coefficients), roots, square,
                      "positive_diagonal_principal_function", value=value)
    # Sylvester's exact criterion also rejects indefinite matrices with a
    # positive determinant; nonsingularity alone would be insufficient.
    for size in range(1, 5):
        minor = _submatrix(a, range(size), range(size)).det().real
        if minor.sign() <= 0:
            raise ExactSelectionError("principal inverse square root requires positive definiteness")
    characteristic = a.charpoly()
    i1, i2, i3, i4 = (-characteristic[3].real, characteristic[2].real,
                       -characteristic[1].real, characteristic[0].real)
    square = a @ a
    # If this same positive matrix has only two distinct eigenvalues, its
    # principal function reduces exactly to a degree-one polynomial.  The
    # relation is tested entry by entry; no numerical rank or root grouping
    # is used.  This cancels symmetric-sum radicals that would otherwise be
    # introduced and later removed by the general source14.8 expression.
    trace2 = i1*i1-2*i2
    trace3 = i1*i1*i1-3*i1*i2+3*i3
    variance = 4*trace2-i1*i1
    if not variance.is_zero():
        alpha = (4*trace3-i1*trace2)/variance
        beta = (trace2-alpha*i1)/4
        if square == a*alpha+eye(4)*beta:
            if alpha.sign() <= 0 or beta.sign() >= 0:
                raise ExactSelectionError("positive two-root matrix has invalid scalar invariants")
            r = sqrt(-beta)
            s = sqrt(alpha+2*r)
            notify("selected_positive_sqrt_exact_quadratic_identity")
            return finish(eye(4)*(alpha+r)-a, (r, s), (-beta)*(alpha+2*r),
                          "exact_quadratic_principal_function_positive_denominator")
    inverse = (-(square @ a)+square*i1-a*i2+eye(4)*i3)*(1/i4)
    pairing = [-(i1*i1*i4+i3*i3-4*i2*i4), i1*i3-4*i4, -i2, Real(1)]
    notify("selected_positive_sqrt_pairing_roots")
    roots = real_roots(pairing)
    if sum(multiplicity for _, multiplicity in roots) != 3:
        raise ExactSelectionError("positive Gram pairing cubic did not retain three real roots")
    notify("selected_positive_sqrt_symmetric_sums")
    d = sqrt(i4)
    w = sum((sqrt(root+2*d)*multiplicity for root, multiplicity in roots), Real(0))
    u = sqrt(i1+2*w)
    v = sqrt(i3+2*d*w)
    notify("selected_positive_sqrt_literal14_8_polynomial")
    fs = u*w-v
    ns = u*w*v-v*v-u*u*d
    if ns.sign() <= 0:
        raise ExactSelectionError("source14.9 positive singular-sum denominator failed")
    a3 = 2*u*w-u*u*u-v
    a1 = u*d-u*u*v+u*w*w-w*v
    return finish(eye(4)*a1+a*a3+square*u+inverse*(fs*d), (ns,),
                  ns*ns if with_factorization else None,
                  "source14.8_literal_polynomial_positive_Ns_denominator")


def _interval_matrix(a):
    return [[ComplexInterval.coerce(a[i, j]) for j in range(a.cols)] for i in range(a.rows)]


def _interval_algebraic_matrix(a, bits):
    return [[ComplexInterval(_coarse_real_interval(a[i, j].real, bits),
                             _coarse_real_interval(a[i, j].imag, bits))
             for j in range(a.cols)] for i in range(a.rows)]


def _coarse_real_interval(value, bits):
    """A directed dyadic enclosure needs only an exact floor, not a tie test.

    The upper endpoint is deliberately one grid unit above the floor even for
    an exactly representable value.  This avoids a needless algebraic equality
    decision; every coarse stopping rule uses the resulting certified width.
    """
    scale = 1 << bits
    lower = (value*scale).floor()
    return RationalInterval(Fraction(lower, scale), Fraction(lower+1, scale))


def _im_kron(a, b):
    return [[a[i//len(b)][j//len(b[0])]*b[i % len(b)][j % len(b[0])]
             for j in range(len(a[0])*len(b[0]))]
            for i in range(len(a)*len(b))]


def _im_add(a, b):
    return [[x+y for x, y in zip(arow, brow)] for arow, brow in zip(a, b)]


def _im_scale(a, x):
    return [[v*x for v in row] for row in a]


def _im_transpose(a):
    return [list(row) for row in zip(*a)]


def _im_dagger(a):
    return [[v.conjugate() for v in row] for row in _im_transpose(a)]


def _im_mul(a, b):
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))), ComplexInterval())
             for j in range(len(b[0]))] for i in range(len(a))]


def _im_trace(a):
    return sum((a[j][j] for j in range(len(a))), ComplexInterval())


def _im_round(a, bits):
    return [[value.rounded(bits) for value in row] for row in a]


def left_invariant(a):
    """Exact scalar-phase-invariant marker (5.18)--(5.20)."""
    sy = kron(Y, Y)
    basis = [sy @ kron(I2, p)*Complex(0, 1) for p in PAULI]
    n = _matrix(3, 3, lambda i, j: _trace(basis[j].H @ a.T @ basis[i] @ a)/4)
    commutator = n @ n.H - n.H @ n
    return _matrix(3, 3, lambda i, j: commutator[i, j].real)


def _interval_marker(a):
    sy = kron(Y, Y)
    basis = [_interval_matrix(sy @ kron(I2, p)*Complex(0, 1)) for p in PAULI]
    n = [[None]*3 for _ in range(3)]
    for i in range(3):
        transformed = _im_mul(_im_mul(_im_transpose(a), basis[i]), a)
        for j in range(3):
            n[i][j] = _im_trace(_im_mul(_im_dagger(basis[j]), transformed))/4
    nn = _im_mul(n, _im_dagger(n))
    nhn = _im_mul(_im_dagger(n), n)
    return [[(nn[i][j]-nhn[i][j]).real for j in range(3)] for i in range(3)]


class ProtectedPolarEvaluator:
    """Rational data retained for directed-interval equation (14.8)."""

    def __init__(self, cross_matrix):
        if (cross_matrix.rows, cross_matrix.cols) != (4, 4):
            raise ValueError("4x4 cross matrix required")
        self.original = cross_matrix
        # Enforce the rational reference contract before any interval work.
        parts = [_fraction(part) for i in range(4) for j in range(4)
                 for part in (cross_matrix[i, j].real, cross_matrix[i, j].imag)]
        self.height = max(1, *(max(abs(q.numerator).bit_length(), q.denominator.bit_length()) for q in parts))
        norm2 = _fraction(squared_frobenius(cross_matrix))
        if norm2 == 0 or cross_matrix.det().is_zero():
            raise ValueError("protected nonsingular cross matrix required")
        scaling = Fraction(1)
        while norm2 > 1:
            scaling /= 2
            norm2 /= 4
        while norm2 < Fraction(1, 4):
            scaling *= 2
            norm2 *= 4
        self.scale = scaling
        self.x = cross_matrix*scaling
        gram = self.x.H @ self.x
        gram2 = gram @ gram
        i1 = _fraction(_trace(gram).real)
        t2 = _fraction(_trace(gram2).real)
        t3 = _fraction(_trace(gram2 @ gram).real)
        i2 = (i1*i1-t2)/2
        i3 = (i1**3-3*i1*t2+2*t3)/6
        i4 = _fraction(gram.det().real)
        self.invariants = i1, i2, i3, i4
        self.pairing_polynomial = (-(i1*i1*i4+i3*i3-4*i2*i4), i1*i3-4*i4, -i2, Fraction(1))
        determinant = self.x.det()
        self.det_interval = ComplexInterval.coerce(determinant)
        self.det_squared = _fraction(_abs2(determinant))
        self.d0 = 0
        while Fraction(1, 1 << (2*self.d0)) > self.det_squared:
            self.d0 += 1
        self.xi = _interval_matrix(self.x)
        self.gi = _interval_matrix(gram)
        self.g2i = _interval_matrix(gram2)
        self.adji = _interval_matrix(self.x.H.inverse()*self.x.H.det())
        self.identity = _interval_matrix(eye(4))

    def polar_intervals(self, bits):
        i1, _, i3, _ = self.invariants
        ds = RationalInterval(self.det_squared).sqrt(bits)
        roots = [(root.rounded(bits), multiplicity)
                 for root, multiplicity in cubic_root_enclosures(self.pairing_polynomial, bits)]
        if sum(multiplicity for _, multiplicity in roots) != 3:
            raise ExactSelectionError("positive Gram pairing cubic must have three real roots")
        ws = RationalInterval(0)
        for root, multiplicity in roots:
            radicand = (root + 2*ds).rounded(bits)
            if radicand.lo <= 0:
                raise ZeroDivisionError("positive pairing radicand not yet separated from zero")
            ws = (ws + multiplicity*radicand.sqrt(bits)).rounded(bits)
        us = (i1+2*ws).sqrt(bits)
        vs = (i3+2*ds*ws).rounded(bits).sqrt(bits)
        fs = (us*ws-vs).rounded(bits)
        ns = (us*ws*vs-vs**2-us**2*ds).rounded(bits)
        if ns.lo <= 0:
            raise ZeroDivisionError("positive polar denominator not yet separated from zero")
        a3 = (2*us*ws-us**3-vs).rounded(bits)
        a1 = (us*ds-us**2*vs+us*ws**2-ws*vs).rounded(bits)
        poly = _im_round(_im_add(_im_add(_im_scale(self.identity, a1), _im_scale(self.gi, a3)),
                                 _im_scale(self.g2i, us)), bits)
        phase = (self.det_interval/ds).rounded(bits)
        numerator = _im_round(_im_add(_im_mul(self.xi, poly), _im_scale(self.adji, phase*fs)), bits)
        return [[(v/ns).rounded(bits) for v in row] for row in numerator], roots

    def marker(self, delta):
        """Return rational H_g with rigorously proved ||H_g-G||op < delta."""
        delta = Fraction(delta)
        if delta <= 0:
            raise ValueError("positive marker tolerance required")
        bits = self.height+_ceil_log2_reciprocal(delta)+self.d0+16
        attempts = []
        while True:
            try:
                polar, roots = self.polar_intervals(bits)
                marker = _interval_marker(polar)
                width = max(x.width for row in marker for x in row)
                attempts.append(dict(bits=bits, marker_width=_rational_text(width)))
                if width <= delta/6:
                    mids = [[x.midpoint for x in row] for row in marker]
                    symmetric = [[(mids[i][j]+mids[j][i])/2 for j in range(3)] for i in range(3)]
                    tr = sum(symmetric[i][i] for i in range(3))/3
                    for i in range(3):
                        symmetric[i][i] -= tr
                    # Projection onto symmetric traceless matrices is a Frobenius
                    # contraction; nine entry radii <= delta/12 give delta/4.
                    return Matrix(symmetric), dict(
                        method="directed_rational_eq_14_8_and_exterior_square",
                        delta=_rational_text(delta), operator_error_upper=_rational_text(delta/4),
                        working_bits=bits, precision_doublings=len(attempts)-1,
                        attempts=attempts, positive_denominator_certified=True,
                        marker_intervals=[[x.to_json() for x in row] for row in marker],
                        pairing_roots=[dict(enclosure=r.to_json(), multiplicity=m) for r, m in roots])
            except ZeroDivisionError:
                attempts.append(dict(bits=bits, denominator_or_positive_radicand_unresolved=True))
            bits *= 2


def protected_marker(cross_matrix, alpha):
    """Certified coarse marker plus exact division-free test (5.34)--(5.35)."""
    alpha = Fraction(alpha)
    h, evidence = ProtectedPolarEvaluator(cross_matrix).marker(alpha**4/(1 << 16))
    det = _fraction(h.det().real)
    cofactors = []
    for i in range(3):
        for j in range(3):
            minor = _submatrix(h, [r for r in range(3) if r != j], [c for c in range(3) if c != i])
            cofactors.append(abs(_fraction(minor.det().real)))
    gamma = alpha**4/1024
    small = abs(det) <= gamma*max(cofactors)
    evidence.update(threshold_gamma=_rational_text(gamma), determinant=_rational_text(det),
                    maximum_adjugate_entry=_rational_text(max(cofactors)),
                    small_correction_range=small, threshold_comparison_exact=True)
    return dict(sign=0 if small else -_sign(det), small=small, rational_marker=h, evidence=evidence)


def _round_fraction(q):
    q = Fraction(q)
    return (q+Fraction(1, 2)).numerator // (q+Fraction(1, 2)).denominator


def _round_real(q):
    q = Real(q)
    # Exact half-up tie convention; no finite precision can change a branch.
    return (q+Real(Fraction(1, 2))).floor()


def _approximate_real(q, bits):
    return _coarse_real_interval(Real(q), bits).midpoint


class AxisFamily:
    """Exact direction map and certified integer cubics of §§4.1--4.4."""

    def __init__(self, proxy, p):
        self.proxy, self.p = proxy, p
        self.h = Fraction(1, 1 << (p+44))
        delta = self.h*self.h/256
        self.compressions = [proxy @ kron(pauli, eye(4)) @ proxy.H for pauli in PAULI]
        self.t = _matrix(3, 3, lambda i, j: _trace(kron(PAULI[j], eye(4)) @ self.compressions[i]).real/8)
        # P is the exact rational proxy.  Enforce its rational T contract.
        for i in range(3):
            for j in range(3):
                _fraction(self.t[i, j].real)
        b = _submatrix(self.t, range(3), (2, 0))
        gram = b.T @ b
        determinant = gram.det().real
        tr = _trace(gram).real
        if determinant > Real(0) and 577**2*determinant >= 576*tr*tr:
            self.direction, self.rg, self.ug = self.t, eye(3), eye(2)
            self.branch = "direct"
        else:
            integers = [[_round_fraction(_fraction(self.t[i, j].real)/delta) for j in range(3)] for i in range(3)]
            if not any(x for row in integers for x in row):
                integers = [[int(i == j) for j in range(3)] for i in range(3)]
            else:
                longest = max(range(3), key=lambda i: (sum(v*v for v in integers[i]), -i))
                rr = integers[longest]
                coordinate = min(range(3), key=lambda j: (abs(rr[j]), j))
                other = next(i for i in range(3) if i != longest)
                r, s = _vector(rr), _vector(integers[other])
                axis = _column(eye(3), coordinate)
                sign = 1 if _dot(_cross(r, s), _cross(r, axis)).sign() >= 0 else -1
                integers[other][coordinate] += sign
            vg = Matrix(integers)
            longest = max(range(3), key=lambda i: (sum(v*v for v in integers[i]), -i))
            r = _vector(integers[longest])
            rg = sqrt(_dot(r, r))
            eg = r*(1/rg)
            coordinate = min(range(3), key=lambda j: (abs(integers[longest][j]), j))
            uu = _unit(_cross(eg, _column(eye(3), coordinate)))
            ww = _cross(eg, uu)
            if squared_frobenius(vg @ ww) > squared_frobenius(vg @ uu):
                uu, ww = ww, uu
            sigma = sqrt(squared_frobenius(vg @ uu))
            ag = sigma/rg
            vv = (ww+eg*ag)*(1/sqrt(1+ag*ag))
            frame = _columns([vv, _cross(uu, vv), uu])
            frame_trace = _trace(frame).real
            q = [[Real(0) for _ in range(4)] for _ in range(4)]
            q[0][0] = (1+frame_trace)/4
            for i in range(3):
                q[i+1][i+1] = (1+2*frame[i, i].real-frame_trace)/4
            for i, (a, b0) in enumerate(((1, 2), (2, 0), (0, 1))):
                q[0][i+1] = q[i+1][0] = (frame[a, b0].real-frame[b0, a].real)/4
            for i in range(3):
                for j in range(i+1, 3):
                    q[i+1][j+1] = q[j+1][i+1] = (frame[i, j].real+frame[j, i].real)/4
            approximations = [_approximate_real(q[j][j], 7) for j in range(4)]
            pivot = max(range(4), key=lambda j: (approximations[j], -j))
            if q[pivot][pivot] < Real(Fraction(7, 32)):
                raise ExactSelectionError("quaternion pivot lower bound failed")
            qp = sqrt(q[pivot][pivot])
            quaternion = [q[j][pivot]/qp for j in range(4)]
            mg = max(abs(v) for row in integers for v in row)
            grid = 1 << (14+mg.bit_length())
            ts = {j: _round_real(grid*quaternion[j]/(1+quaternion[pivot]))
                  for j in range(4) if j != pivot}
            square = sum(t*t for t in ts.values())
            denominator = grid*grid+square
            qr = [Fraction(2*grid*ts[j], denominator) if j != pivot
                  else Fraction(grid*grid-square, denominator) for j in range(4)]
            self.ug = _quat_matrix(qr)
            self.rg = _matrix(3, 3, lambda i, j: _trace(PAULI[i] @ self.ug @ PAULI[j] @ self.ug.H).real/2)
            self.direction, self.branch = vg, "integer_conditioned_plane"
        self.zp = self.direction @ _column(self.rg, 2)
        self.xp = self.direction @ _column(self.rg, 0)
        self.e = _unit(_cross(self.zp, self.xp))

    def at(self, z, xi=None):
        z = Fraction(z)
        a, b = 1-z, z
        uy = self.ug @ Matrix([[a, -b], [b, a]])*(1/sqrt(Real(a*a+b*b)))
        ll = self.zp*(a*a-b*b)+self.xp*(2*a*b)
        f = _cross(_unit(ll), self.e)
        if xi is None:
            return self.e, f, uy
        c, s = square_coordinates(xi)
        x = _unit(self.e*c+f*s)
        return x, axis_to_su2(x), uy

    def cubic(self, z):
        e, f, uy = self.at(z)
        p = self.p
        j = max(3*(p+46)+16, 4*(p+44)+16,
                3*max(p+34, p+33+2*(p+23).bit_length())+8)
        scale = 1 << (j+24)
        bits = j+32
        observables = [_interval_matrix(a) for a in self.compressions]
        ident = _interval_matrix(eye(4))
        while True:
            ket = [[row[0]] for row in _interval_algebraic_matrix(uy, bits)]
            selector = _im_kron(ket, ident)

            def compression(v):
                coefficients = [_coarse_real_interval(v[k, 0].real, bits) for k in range(3)]
                observable = _im_add(_im_add(_im_scale(observables[0], coefficients[0]),
                                             _im_scale(observables[1], coefficients[1])),
                                     _im_scale(observables[2], coefficients[2]))
                h = _im_mul(_im_mul(_im_dagger(selector), observable), selector)
                return _im_add(h, _im_scale(ident, -_im_trace(h)/4))

            a, b = compression(e), compression(f)
            aa, bb = _im_mul(a, a), _im_mul(b, b)
            gamma = [_im_trace(_im_mul(aa, a)).real, 3*_im_trace(_im_mul(aa, b)).real,
                     3*_im_trace(_im_mul(a, bb)).real, _im_trace(_im_mul(bb, b)).real]
            if max(value.width for value in gamma) <= Fraction(1, 1 << (j+26)):
                break
            bits *= 2
        # Certified interval reading and dyadic rounding satisfy (4.26), without
        # creating an algebraic extension for every coarse matrix product.
        hat = [Fraction(_round_fraction(value.midpoint*scale), scale) for value in gamma]
        if hat[0] == 0:
            hat[0] = Fraction(1, scale)
        magnitude = max(abs(x) for x in hat)
        ns = [_round_fraction((1 << j)*x/magnitude) for x in hat]
        if ns[0] == 0:
            ns[0] = _sign(hat[0])
        return tuple(ns), dict(J=j, normalization_scale=_rational_text(magnitude/Fraction(1 << j)),
                              certified_directed_interval_rounding=True, working_bits=bits,
                              coefficient_error_upper=_rational_text(Fraction(15, 1 << j)),
                              moment_error_upper=_rational_text(Fraction(128, 1 << j)))


def _protected_half(a, beta):
    """Exact complete pivoting and one remaining diagonal edit, §5.1."""
    beta = Fraction(beta)
    original = [[a[i, j] for j in range(4)] for i in range(4)]
    work = [list(row) for row in original]
    rows, cols, inserted = list(range(4)), list(range(4)), []
    for k in range(4):
        i, j = max(((i, j) for i in range(k, 4) for j in range(k, 4)),
                   key=lambda ij: (_fraction(_abs2(work[ij[0]][ij[1]])), -ij[0], -ij[1]))
        if _abs2(work[i][j]) < Real(beta*beta):
            for u in range(k, 4):
                original[rows[u]][cols[u]] += 8*beta
                inserted.append((rows[u], cols[u]))
            break
        if i != k:
            work[k], work[i] = work[i], work[k]
            rows[k], rows[i] = rows[i], rows[k]
        if j != k:
            for row in work:
                row[k], row[j] = row[j], row[k]
            cols[k], cols[j] = cols[j], cols[k]
        for r in range(k+1, 4):
            multiplier = work[r][k]/work[k][k]
            for c in range(k+1, 4):
                work[r][c] -= multiplier*work[k][c]
    return Matrix(original), inserted


def prepare_protected_stack(transformed_proxy, beta):
    """Retain the fixed rational X_c=B_c Gamma^-1 A_c^H of (5.8)/(14.2)."""
    beta = Fraction(beta)
    scale = Fraction(512, 1)/beta
    rounded = _matrix(8, 4, lambda i, j: Complex(
        Fraction(_round_real(transformed_proxy[i, j].real*scale), 1)/scale,
        Fraction(_round_real(transformed_proxy[i, j].imag*scale), 1)/scale))
    return _finish_protected_stack(rounded, beta, transformed_proxy=transformed_proxy)


def _finish_protected_stack(rounded, beta, **retained):
    ac, edit_a = _protected_half(_submatrix(rounded, range(4), range(4)), beta)
    bc, edit_b = _protected_half(_submatrix(rounded, range(4, 8), range(4)), beta)
    stack = _vstack(ac, bc)
    gram = stack.H @ stack
    if gram.det().is_zero():
        raise ExactSelectionError("protected stack Gram matrix is singular")
    gram_inverse = gram.inverse()
    cross_matrix = bc @ gram_inverse @ ac.H
    if cross_matrix.det().is_zero():
        raise ExactSelectionError("protected cross matrix is singular")
    return dict(ac=ac, bc=bc, gram=gram, gram_inverse=gram_inverse,
                cross_matrix=cross_matrix, **retained,
                protected_edits=(edit_a, edit_b), beta=beta,
                coefficient_source="exact Gaussian-rational protected common stack")


def prepare_protected_stack_from_axes(proxy, ux, uy, beta):
    """Certified finite reading before exact recovery, as required in §5.1.

    No exact algebraic 8x8 product is constructed at a coarse marker.  The
    fixed rational proxy and enclosures of the exact retained spinors are
    multiplied with directed rational arithmetic.  The resulting rational
    halves are the sole reference for their cross matrix and later polar.
    """
    beta = Fraction(beta)
    scale = Fraction(512)/beta
    bits = _ceil_log2_reciprocal(beta)+16
    proxy_interval = _interval_matrix(proxy)
    ident = _interval_matrix(eye(4))
    while True:
        xi = _im_kron(_interval_algebraic_matrix(ux, bits), ident)
        yi = _im_kron(_interval_algebraic_matrix(uy, bits), ident)
        transformed = _im_mul(_im_mul(_im_dagger(yi), proxy_interval), xi)
        width = max(part.width for row in transformed for value in row[:4]
                    for part in (value.real, value.imag))
        if width <= beta/1024:
            break
        bits *= 2
    rounded = Matrix([[Complex(Fraction(_round_fraction(transformed[i][j].real.midpoint*scale), 1)/scale,
                               Fraction(_round_fraction(transformed[i][j].imag.midpoint*scale), 1)/scale)
                       for j in range(4)] for i in range(8)])
    # A midpoint contributes <=beta/2048 and grid rounding <=beta/1024
    # in each real component.  64 components give <beta/64 Frobenius error.
    return _finish_protected_stack(
        rounded, beta, original_proxy=proxy, ux=ux, uy=uy,
        reading_evidence=dict(method="directed_rational_outer_basis_product",
                              working_bits=bits,
                              component_error_upper=_rational_text(3*beta/2048),
                              stack_frobenius_error_upper=_rational_text(3*beta/256)))


def _generalized_orthonormal_basis(kernel, gram):
    """Deterministic whole-kernel orthonormalization for the Γ inner product."""
    basis = []
    for original in kernel:
        vector = original
        for previous in basis:
            coefficient = (previous.H @ gram @ vector)[0, 0]
            vector = vector-previous*coefficient
        norm2 = (vector.H @ gram @ vector)[0, 0].real
        if norm2.is_zero():
            continue
        if norm2.sign() < 0:
            raise ExactSelectionError("positive Gram inner product became negative")
        # The positive norm does not affect the first-coordinate phase.
        # Select that phase before adjoining sqrt(norm2), so its occurrence
        # inside first/sqrt(abs(first)^2) cancels symbolically in advance.
        first = next(vector[i, 0] for i in range(vector.rows) if not vector[i, 0].is_zero())
        if first.imag.is_zero():
            if first.real.sign() < 0:
                vector = -vector
        else:
            vector = vector*(first.conjugate()/sqrt(_abs2(first)))
        vector = vector*(1/sqrt(norm2))
        basis.append(vector)
    return basis


def _real_basis_orientation(basis):
    """Exact sign for a real basis already proved Γ-orthonormal.

    Nonsingularity is supplied by the whole-kernel construction.  A directed
    rational Leibniz determinant enclosure eventually excludes zero, so this
    loop has no tolerance, guessed sign or iteration limit.  It does not
    assume Euclidean orthogonality or determinant magnitude one.
    """
    terms = [(perm, -1 if sum(perm[i] > perm[j] for i in range(4)
                             for j in range(i+1, 4)) % 2 else 1)
             for perm in permutations(range(4))]
    bits = 8
    while True:
        entries = [[RationalInterval(*basis[i, j].real.interval(bits))
                    for j in range(4)] for i in range(4)]
        determinant = RationalInterval(0)
        for permutation, sign in terms:
            term = RationalInterval(sign)
            for i, j in enumerate(permutation):
                term *= entries[i][j]
            determinant += term
        if determinant.lo > 0:
            orientation = 1
            break
        if determinant.hi < 0:
            orientation = -1
            break
        bits *= 2
    return orientation, dict(method="directed_rational_real_basis_determinant_sign",
                              nonsingularity_premise="complete Γ-orthonormal basis",
                              entry_interval_bits=bits,
                              determinant_interval=determinant.to_json(),
                              exact_sign=orientation,
                              strict_separation_from_zero=True)


def generalized_common_csd(prepared, whitening, *, verify_identities=False):
    """Evaluate the original common CSD through an exact rational pencil.

    With G=A_c^H A_c and Γ=S_c^H S_c, solve G u=λΓu.  A Γ-orthonormal
    basis U gives V=Γ^(1/2)U, the exact Euclidean eigenbasis of
    Γ^(-1/2)GΓ^(-1/2).  Its repeated-eigenspace basis is deterministic but need
    not equal the first-pivot basis obtained in whitened coordinates.  The
    source allows that freedom; no parameter-tuple equality is claimed.
    """
    ac, bc, gram = (prepared[key] for key in ("ac", "bc", "gram"))
    gram_inverse = prepared.get("gram_inverse")
    if gram_inverse is None:
        gram_inverse = gram.inverse()
    g = ac.H @ ac
    pencil_operator = gram_inverse @ g
    characteristic = pencil_operator.charpoly()
    eigenvalues = list(reversed(real_roots(characteristic)))
    if sum(multiplicity for _, multiplicity in eigenvalues) != 4:
        raise ExactSelectionError("positive Hermitian pencil did not have four real eigenvalues")
    values, vectors, multiplicities = [], [], []
    for value, multiplicity in eigenvalues:
        if value <= Real(0) or value >= Real(1):
            raise ExactSelectionError("protected squared cosine is not strictly between0 and1")
        kernel = (g-gram*value).nullspace()
        if len(kernel) != multiplicity:
            raise ExactSelectionError("rational pencil kernel dimension differs from multiplicity")
        basis = _generalized_orthonormal_basis(kernel, gram)
        if len(basis) != multiplicity:
            raise ExactSelectionError("Γ orthonormalization lost a repeated-kernel dimension")
        values.extend([value]*multiplicity)
        vectors.extend(basis)
        multiplicities.append(multiplicity)
    u = _columns(vectors)
    cs, ss = [sqrt(value) for value in values], [sqrt(1-value) for value in values]
    a0 = ac @ u @ _diagonal([1/value for value in cs])
    a1 = bc @ u @ _diagonal([1/value for value in ss])
    # Γ^(1/2)=Γ Γ^(-1/2); the selected positive function commutes with Γ.
    gamma_sqrt = gram @ whitening
    b0 = u.H @ gamma_sqrt
    # Xc=A1 diag(c*s) A0^H with c*s>0.  Hence A1 A0^H is exactly
    # Xc (Xc^H Xc)^(-1/2).  Evaluate this unique polar in the retained
    # rational cross field instead of multiplying normalized eigenvectors
    # whose temporary radicals cancel.  The actual CSD bases are unchanged.
    cross = prepared["cross_matrix"]
    relative = cross @ positive_inverse_sqrt(cross.H @ cross)
    # A cyclic rational Krylov basis determines the phase of this *same*
    # eigenbasis, without adjoining its whole splitting field for a determinant.
    # U^H Γ K = diag(u_0j) Vandermonde(λ_j).  Nonzero det K forces a simple
    # spectrum and nonzero first coordinates, which our phase convention makes
    # positive.  Four descending eigenvalues have six negative differences,
    # hence a positive Vandermonde determinant.
    seed = gram_inverse @ _column(eye(4), 0)
    krylov_columns = [seed]
    for _ in range(3):
        krylov_columns.append(pencil_operator @ krylov_columns[-1])
    determinant_k = _columns(krylov_columns).det()
    orientation_evidence = None
    if not determinant_k.is_zero():
        phase_u = determinant_k*(1/sqrt(_abs2(determinant_k)))
        determinant_method = "exact_cyclic_rational_Krylov_positive_Vandermonde_identity"
    elif all(value.imag.is_zero() for value in u):
        orientation, orientation_evidence = _real_basis_orientation(u)
        phase_u = Complex(orientation)
        determinant_method = "exact_real_basis_orientation_and_Gram_norm_identity"
    else:
        phase_u = None
    if phase_u is not None:
        determinant_u = phase_u*(1/sqrt(gram.det().real))
        determinant_ac, determinant_bc = ac.det(), bc.det()
        determinant_a0 = determinant_ac*(1/sqrt(_abs2(determinant_ac)))*phase_u
        determinant_a1 = determinant_bc*(1/sqrt(_abs2(determinant_bc)))*phase_u
        determinant_b0 = phase_u.conjugate()
    else:
        determinant_u = u.det()
        determinant_a0 = ac.det()*determinant_u
        determinant_a1 = bc.det()*determinant_u
        for value in cs:
            determinant_a0 /= value
        for value in ss:
            determinant_a1 /= value
        determinant_b0 = determinant_u.conjugate()*sqrt(gram.det().real)
        determinant_method = "exact_full_basis_determinant_noncyclic_case"
    # det(A0)=phase(det Ac)*phase(det U), det(A1) likewise, and
    # det(B0)=conj(phase(det U)).  The common eigenbasis phase therefore
    # cancels before the linked fourth-root ratios enter LEFT and RIGHT.
    determinant_ac, determinant_bc = ac.det(), bc.det()
    determinant_norm_product = sqrt(_abs2(determinant_ac)*_abs2(determinant_bc))
    left_phase_fourth_power = determinant_ac*determinant_bc.conjugate()*(1/determinant_norm_product)
    right_phase_fourth_power = determinant_ac*determinant_bc*(1/determinant_norm_product)
    if verify_identities:
        if u.H @ gram @ u != eye(4):
            raise ExactSelectionError("Γ-orthonormal whole-kernel identity failed")
        if a0.H @ a0 != eye(4) or a1.H @ a1 != eye(4) or b0.H @ b0 != eye(4):
            raise ExactSelectionError("generalized CSD side bases are not unitary")
        if a0 @ _diagonal(cs) @ b0 != ac @ whitening:
            raise ExactSelectionError("generalized CSD upper-half forward identity failed")
        if a1 @ _diagonal(ss) @ b0 != bc @ whitening:
            raise ExactSelectionError("generalized CSD lower-half forward identity failed")
        if a1 @ _diagonal([c*s for c, s in zip(cs, ss)]) @ a0.H != prepared["cross_matrix"]:
            raise ExactSelectionError("generalized CSD does not factor the retained cross")
        if relative != a1 @ a0.H:
            raise ExactSelectionError("retained-cross principal polar changed the left relative")
        if determinant_a0*determinant_a1.conjugate() != left_phase_fourth_power:
            raise ExactSelectionError("protected determinant cancellation changed the left fourth power")
        if determinant_a0*determinant_a1*determinant_b0**2 != right_phase_fourth_power:
            raise ExactSelectionError("protected determinant cancellation changed the right fourth power")
    return dict(a0=a0, a1=a1, b0=b0, cs=cs, ss=ss, relative=relative,
                generalized_basis=u, squared_cosines=tuple(values),
                distinct_squared_cosines=tuple(eigenvalues),
                pencil_operator=pencil_operator, gamma_sqrt=gamma_sqrt,
                left_phase_fourth_power=left_phase_fourth_power,
                right_phase_fourth_power=right_phase_fourth_power,
                phase_fourth_power_witness=dict(
                    method="exact_protected_half_determinants_cancel_common_basis_phase",
                    left_identity="d0 conjugate(d1) = phase(det Ac) conjugate(phase(det Bc))",
                    right_identity="d0 d1 d2^2 = phase(det Ac) phase(det Bc)",
                    right_correction_premise="d3 = conjugate(d0 d1 d2)",
                    common_basis_phase_cancelled=True,
                    positive_normalization_branch=True,
                    expanded_determinant_products_checked=bool(verify_identities)),
                determinant_generalized_basis=determinant_u,
                side_determinants=(determinant_a0, determinant_a1, determinant_b0),
                evidence=dict(method="exact_rational_Hermitian_pencil_equivalent_to_Section3.1",
                              whole_eigenspace_multiplicities=multiplicities,
                              basis_choice="deterministic Γ-inner-product whole-kernel basis",
                              same_individual_basis_as_whitened_first_pivots_claimed=False,
                              retained_cross_positive_factor_identity=True,
                              left_relative_method="retained_rational_cross_unique_principal_polar",
                              left_relative_identity_proof="positive_diagonal_CSD_polar_uniqueness",
                              left_relative_expanded_equality_checked=verify_identities,
                              side_determinant_method=determinant_method,
                              real_basis_orientation=orientation_evidence,
                              forward_matrix_identities_checked=verify_identities))


def _source_ratio_functions(pencil, distinct_squared_cosines):
    """The original positive s/c and c/s functions without basis radicals.

    The protected Hermitian pencil is similar to a Hermitian matrix with
    spectrum strictly in (0,1), hence it is diagonalizable and
    M=T^(-1)-I has positive real eigenvalues.  A certified quadratic identity
    reduces sqrt(M) and its inverse before the CSD eigenfields are mixed.
    Otherwise exact interpolation on every distinct root gives the same
    matrix functions, independently of repeated-eigenspace basis choices.
    """
    roots = tuple(value for value, _ in distinct_squared_cosines)
    if not roots or any(not Real(0) < value < Real(1) for value in roots):
        raise ExactSelectionError("ratio functions require the protected positive pencil spectrum")
    if len(roots) == 1:
        ratio = sqrt((1-roots[0])/roots[0])
        return (eye(4)*ratio, eye(4)*(1/ratio),
                dict(method="single_root_positive_spectral_function",
                     distinct_roots=1, repeated_eigenspaces_retained=True))
    if len(roots) == 2:
        m = pencil.inverse()-eye(4)
        square = m @ m
        t1, t2, t3 = (_trace(value).real for value in (m, square, square @ m))
        variance = 4*t2-t1*t1
        if variance.is_zero():
            raise ExactSelectionError("two distinct positive ratio roots have zero variance")
        alpha = (4*t3-t1*t2)/variance
        beta = (t2-alpha*t1)/4
        if square != m*alpha+eye(4)*beta:
            raise ExactSelectionError("two-root ratio matrix failed its exact quadratic identity")
        if alpha.sign() <= 0 or beta.sign() >= 0:
            raise ExactSelectionError("two positive ratio roots have invalid symmetric invariants")
        r = sqrt(-beta)
        s = sqrt(alpha+2*r)
        return ((m+eye(4)*r)*(1/s),
                (eye(4)*(alpha+r)-m)*(1/(r*s)),
                dict(method="exact_quadratic_positive_spectral_function",
                     distinct_roots=2, quadratic_matrix_identity_checked=True,
                     positivity_premise="protected Hermitian pencil spectrum lies strictly in (0,1)",
                     repeated_eigenspaces_retained=True))
    first, second = zeros(4), zeros(4)
    for value in roots:
        projector = eye(4)
        for other in roots:
            if other == value:
                continue
            projector = projector @ (pencil-eye(4)*other)*(1/(value-other))
        ratio = sqrt((1-value)/value)
        first, second = first+projector*ratio, second+projector*(1/ratio)
    return (first, second,
            dict(method="exact_distinct_root_spectral_interpolation",
                 distinct_roots=len(roots), repeated_eigenspaces_retained=True))


def correlated_right_relative(prepared, generalized, original_columns, complement,
                               correction, *, verify_identities=False,
                               with_factorization=False):
    """Evaluate the same raw B0^H B1 after the source determinant correction.

    U^H Gamma U=I and T=U Lambda U^H Gamma imply
    U f(Lambda) U^H=f(T) Gamma^(-1).  Cancelling this correlated U pair in
    B0^H Zc^H removes only temporary eigenvector normalizations.  The original
    complementary columns, principal polar, column correction, and actual
    B0/B1 factors are retained.  Linked SU(4) phases are applied later.
    """
    ac, bc, gram = (prepared[key] for key in ("ac", "bc", "gram"))
    gram_inverse = prepared.get("gram_inverse")
    if gram_inverse is None:
        gram_inverse = gram.inverse()
    f0, f1, function_evidence = _source_ratio_functions(
        generalized["pencil_operator"], generalized["distinct_squared_cosines"])
    top = _submatrix(original_columns, range(4), range(4))
    bottom = _submatrix(original_columns, range(4, 8), range(4))
    correction_matrix = _diagonal([1, 1, 1, correction.conjugate()])
    scalar_gram = gram[0, 0].real
    if gram == eye(4)*scalar_gram:
        if scalar_gram.sign() <= 0:
            raise ExactSelectionError("protected scalar Gram is not positive")
        # sqrt(g)*(C0/g)*N^(-1/2)=C0*(g*N)^(-1/2).  Keeping the positive
        # scalar inside the same principal function avoids a disposable
        # independent quadratic extension for the whitening normalization.
        coefficient = -f0 @ ac.H @ top + f1 @ bc.H @ bottom
        inverse_data = positive_inverse_sqrt(complement["gram"]*scalar_gram,
                                             with_factorization=True)
        positive_action = coefficient @ inverse_data["numerator"] @ correction_matrix
        scalar_norm_absorbed = True
    else:
        coefficient = (-f0 @ gram_inverse @ ac.H @ top
                       + f1 @ gram_inverse @ bc.H @ bottom)
        inverse_data = complement["inverse_sqrt_factorization"]
        positive_action = (generalized["gamma_sqrt"] @ coefficient
                           @ inverse_data["numerator"] @ correction_matrix)
        scalar_norm_absorbed = False
    positive_scale = Real(1)
    for factor in inverse_data["positive_scale_factors"]:
        positive_scale *= factor
    relative = positive_action*(1/positive_scale)
    if verify_identities:
        original = generalized["b0"].H @ complement["polar"] @ correction_matrix
        if relative != original:
            raise ExactSelectionError("correlated expression changed the source right relative")
    evidence = dict(
        method="source_CSD_correlated_right_relative",
        identity="U f(Lambda) U^H = f(T) Gamma^(-1)",
        proof_status="proved_by_exact_source_matrix_identities",
        spectral_functions=function_evidence,
        original_complementary_columns_preserved=True,
        original_principal_polar_preserved=True,
        original_last_column_correction_preserved=True,
        actual_CSD_side_matrices_preserved=True,
        scalar_Gram_norm_absorbed=scalar_norm_absorbed,
        scalar_Gram_guard="exact Gamma = g I, g > 0" if scalar_norm_absorbed else None,
        scalar_Gram_identity=("sqrt(g) (C0/g) N^(-1/2) = C0 (g N)^(-1/2)"
                              if scalar_norm_absorbed else None),
        expanded_matrix_equality_checked=bool(verify_identities))
    factorization = dict(
        positive_action=positive_action,
        positive_scale_factors=inverse_data["positive_scale_factors"],
        positive_scale_square=inverse_data["positive_scale_square"],
        proof=dict(method="same_source_right_relative_with_retained_positive_scalar_denominator",
                   inverse_sqrt_constructor=inverse_data["proof"],
                   identity="positive_action = product(positive_scale_factors) * right_relative_raw",
                   original_CSD_side_matrices_and_phase_correction_preserved=True,
                   expanded_identity_checked=bool(verify_identities)))
    if verify_identities:
        if positive_action != relative*positive_scale:
            raise ExactSelectionError("positive action changed the source right relative")
        if inverse_data["positive_scale_square"] != positive_scale*positive_scale:
            raise ExactSelectionError("positive scale square is not the source factor product square")
    return (relative, evidence, factorization) if with_factorization else (relative, evidence)


def recover_protected_csd(prepared, progress=None, *, verify_identities=False,
                          materialize_matrices=True):
    """Exact common whitening, common CSD and balancing (5.7)--(5.15)."""
    ac, bc, gram = (prepared[k] for k in ("ac", "bc", "gram"))
    notify = progress if progress is not None else lambda event: None
    notify("selected_common_whitening")
    whitening = _matrix_function_positive(gram, lambda x: 1/sqrt(x))
    notify("selected_exact_generalized_csd_eigenspaces")
    generalized = generalized_common_csd(prepared, whitening, verify_identities=verify_identities)
    a0, a1, b0, cs, ss, relative = (generalized[key] for key in ("a0", "a1", "b0", "cs", "ss", "relative"))
    zc = _vstack(-(a0 @ _diagonal(ss)), a1 @ _diagonal(cs))
    notify("selected_exact_complementary_columns")
    if "transformed_proxy" in prepared:
        complementary_columns = _submatrix(prepared["transformed_proxy"], range(8), range(4, 8))
    else:
        # Only the original complementary columns are required by (5.12).
        # Retaining the source factorization avoids a needless full 8x8 product.
        complementary_columns = (kron(prepared["uy"].H, eye(4)) @ prepared["original_proxy"]
                                 @ kron(_column(prepared["ux"], 1), eye(4)))
    complement = complementary_polar(prepared, zc, complementary_columns,
                                     generalized["side_determinants"],
                                     progress=notify, verify_identities=verify_identities)
    b1 = complement["polar"]
    circles = [Complex(c0, s0) for c0, s0 in zip(cs, ss)]
    raw_determinants = [*generalized["side_determinants"], complement["polar_determinant"]]
    # The unit side determinants cancel in this product exactly.  Retaining
    # the augmented-determinant quotient avoids rebuilding the CSD field.
    determinant = complement["total_side_determinant"]
    notify("selected_csd_unit_determinant_correction")
    # Every raw side is unitary by the preceding exact construction.  Its
    # determinant reciprocal is its conjugate, with no new norm expression.
    b1 = b1 @ _diagonal([1, 1, 1, determinant.conjugate()])
    raw_determinants[3] = (raw_determinants[0]*raw_determinants[1]*raw_determinants[2]).conjugate()
    notify("selected_correlated_right_relative")
    right_relative, right_evidence, right_factorization = correlated_right_relative(
        prepared, generalized, complementary_columns, complement, determinant,
        verify_identities=verify_identities, with_factorization=True)
    completed = None
    if materialize_matrices:
        notify("selected_csd_completed_matrix_materialization")
        completed = block_diag(a0, a1) @ central_matrix(circles) @ block_diag(b0, b1)
    balanced = [circle_sqrt(Complex(0, 1)*circles[j]*circles[3-j].conjugate()) for j in (0, 1)]
    balanced += [Complex(0, 1)*balanced[1].conjugate(), Complex(0, 1)*balanced[0].conjugate()]
    matrix = None
    if materialize_matrices:
        notify("selected_csd_balanced_matrix_materialization")
        matrix = block_diag(a0, a1) @ central_matrix(balanced) @ block_diag(b0, b1)
    notify("selected_exact_csd_ready")
    return dict(blocks=(a0, a1, b0, b1), circles=tuple(balanced), relative=relative,
                right_relative_raw=right_relative,
                right_relative_evaluation=right_evidence,
                right_kak_factorization=right_factorization,
                left_phase_fourth_power=generalized["left_phase_fourth_power"],
                right_phase_fourth_power=generalized["right_phase_fourth_power"],
                phase_fourth_power_witness=generalized["phase_fourth_power_witness"],
                cross_matrix=prepared["cross_matrix"], common_whitening=whitening,
                completed_matrix=completed, reconstruction=matrix,
                protected_edits=prepared["protected_edits"],
                raw_determinants=tuple(raw_determinants),
                exact_common_cross_retained=True, exact_csd_reconstruction=True,
                dense_diagnostic_matrices_materialized=bool(materialize_matrices),
                csd_evaluation=generalized["evidence"],
                complementary_polar_evaluation=complement["evidence"])


def complementary_polar(prepared, zc, original_columns, side_determinants,
                        *, progress=None, verify_identities=False):
    """The same polar in (5.12), evaluated before mixing CSD eigenfields.

    Zc Zc^H=I-Sc Γ^(-1) Sc^H is rational.  Thus the Gram of
    M=Zc^H G_R can be evaluated using the original columns and this rational
    projector.  The determinant follows from the exact block-triangular
    factorization of [Sc,G_R] in the unitary [Yc,Zc] basis.  No polar phase is
    discarded, and the original complementary columns are not replaced.
    """
    notify = progress if progress is not None else lambda event: None
    ac, bc, gram = (prepared[key] for key in ("ac", "bc", "gram"))
    gram_inverse = prepared.get("gram_inverse")
    if gram_inverse is None:
        gram_inverse = gram.inverse()
    stack = _vstack(ac, bc)
    projector = eye(8)-stack @ gram_inverse @ stack.H
    notify("selected_complement_rational_projector_gram")
    complement_gram, gram_evidence = source_complementary_gram(
        prepared, projector, original_columns, progress=notify)
    notify("selected_complement_inverse_square_root")
    inverse_data = positive_inverse_sqrt(complement_gram, progress=notify,
                                         with_factorization=True)
    inverse_sqrt = inverse_data["value"]
    notify("selected_complement_polar_product")
    polar = zc.H @ (original_columns @ inverse_sqrt)
    notify("selected_complement_determinant_identity")
    augmented_determinant, determinant_evidence = source_complementary_determinant(
        prepared, original_columns, progress=notify)
    notify("selected_complement_determinant_phase_divisions")
    # The Gram determinant (equivalently the unitary [Yc,Zc] block
    # factorization) gives |det[Sc,GR]|^2=det(Gamma)*det(N).  Both norms
    # are positive.  Normalize the augmented determinant itself, avoiding
    # two related square-root fields that would subsequently cancel.
    if augmented_determinant.is_zero():
        raise ExactSelectionError("protected complementary determinant is zero")
    if augmented_determinant.imag.is_zero():
        total_side_determinant = Complex(augmented_determinant.real.sign())
        phase_normalization = "exact_nonzero_real_sign"
    elif augmented_determinant.real.is_zero():
        total_side_determinant = Complex(0, augmented_determinant.imag.sign())
        phase_normalization = "exact_nonzero_imaginary_sign"
    else:
        total_side_determinant = augmented_determinant*(1/sqrt(_abs2(augmented_determinant)))
        phase_normalization = "positive_norm_of_original_augmented_determinant"
    determinant = total_side_determinant
    for side in side_determinants:
        # These are determinants of the constructed unitary side matrices.
        determinant *= side.conjugate()
    notify("selected_complement_determinant_phase_ready")
    if verify_identities:
        if _abs2(augmented_determinant) != gram.det().real*complement_gram.det().real:
            raise ExactSelectionError("augmented determinant Gram norm identity failed")
        if projector != zc @ zc.H:
            raise ExactSelectionError("complementary rational projector identity failed")
        original_m = zc.H @ original_columns
        if complement_gram != original_m.H @ original_m:
            raise ExactSelectionError("complementary Gram identity failed")
        if polar != exact_polar(original_m):
            raise ExactSelectionError("complementary polar changed from (5.12)")
        if polar.det() != determinant:
            raise ExactSelectionError("complementary determinant phase identity failed")
    return dict(polar=polar, polar_determinant=determinant,
                inverse_sqrt=inverse_sqrt, gram=complement_gram,
                inverse_sqrt_factorization=inverse_data,
                total_side_determinant=total_side_determinant,
                evidence=dict(method="source5.12_rational_complement_projector_identity",
                              same_original_complementary_columns=True,
                              gram_evaluation=gram_evidence,
                              augmented_determinant_evaluation=determinant_evidence,
                              matrix_function_method="source14.8_principal_function_with_exact_diagonal_or_quadratic_reduction",
                              determinant_phase_preserved=True,
                              determinant_phase_normalization=phase_normalization,
                              determinant_norm_identity="abs(det[Sc,GR])^2 = det(Gamma) det(N)",
                              determinant_norm_identity_proof="exact_Gram_Schur_complement_identity",
                              determinant_norm_identity_expanded_checked=bool(verify_identities),
                              unit_phase_reciprocals_by_conjugation=True,
                              forward_matrix_identities_checked=verify_identities))


def compact_density_field(density):
    """Retain all density coordinates in one exact selected real field.

    Independent minimal-polynomial atoms for related coordinates can conceal
    cancellations from a compositum engine.  The source §12.2 common-field
    construction proves rational representations in one selected primitive
    element.  This helper imports that element once and evaluates every
    coordinate in it; no selected embedding or original spinor is changed.
    """
    from . import exact_scalar as scalar
    from .exact_field_extension import common_coefficient_field
    from .exact_numberfield import _minpoly

    if density.rows != 2 or density.cols != 2 or density != density.H:
        raise ValueError("Hermitian two-dimensional density required")
    coordinates = [density[0, 0].real, density[0, 1].real,
                   density[0, 1].imag, density[1, 1].real]
    raw = [scalar._qq(value._v) for value in coordinates]
    common = common_coefficient_field(raw)
    if common is None:
        values = [Real._from_raw(value, checked=True) for value in raw]
        field_evidence = dict(method="all_coordinates_rational", field_degree=1,
                              all_embeddings_verified_exactly=True)
    else:
        theta, representations, field_evidence = common
        primitive = Real._from_raw(theta, checked=True)
        values = []
        for representation in representations:
            value = Real(0)
            for coefficient in reversed(representation):
                value = value*primitive+coefficient
            values.append(value)
        field_evidence = dict(field_evidence, field_degree=len(_minpoly(theta)[0])-1)
    off_diagonal = Complex(values[1], values[2])
    result = Matrix([[values[0], off_diagonal],
                     [off_diagonal.conjugate(), values[3]]])
    return result, field_evidence


def _retained_density_field(prepared):
    """An exact within-recovery cache; original basis data are never edited."""
    key = "_exact_complement_density_field"
    if key not in prepared:
        ket = _column(prepared["ux"], 1)
        prepared[key] = compact_density_field(ket @ ket.H)
    return prepared[key]


def source_complementary_determinant(prepared, original_columns, *, progress=None):
    """Exact phase of det[Sc,GR] via a rational homogeneous quartic.

    The protected Ac is invertible.  Its Schur complement is linear in the
    two input-spinor coordinates, and the source output spinor has one common
    scalar normalization.  Five rational samples recover the degree-at-most
    four determinant polynomial exactly.  This avoids a dense algebraic
    eight-dimensional determinant without changing the original columns.
    """
    notify = progress if progress is not None else lambda event: None
    ac, bc = prepared["ac"], prepared["bc"]
    if not all(key in prepared for key in ("original_proxy", "ux", "uy")):
        top = _submatrix(original_columns, range(4), range(4))
        bottom = _submatrix(original_columns, range(4, 8), range(4))
        value = ac.det()*(bottom-bc @ ac.inverse() @ top).det()
        return value, dict(method="exact_protected_Schur_complement",
                           original_column_phase_retained=True)
    uy = prepared["uy"]
    pivot = next(uy[i, j] for i in range(2) for j in range(2)
                 if not uy[i, j].is_zero())
    normalized = uy*(1/pivot)
    normalized = _matrix(2, 2, lambda i, j:
                         Complex(_fraction(normalized[i, j].real),
                                 _fraction(normalized[i, j].imag)))
    transformed = kron(normalized.H, eye(4)) @ prepared["original_proxy"]
    top = _submatrix(transformed, range(4), range(8))
    bottom = _submatrix(transformed, range(4, 8), range(8))
    pencil = bottom-bc @ ac.inverse() @ top
    m0 = _submatrix(pencil, range(4), range(4))
    m1 = _submatrix(pencil, range(4), range(4, 8))
    notify("selected_complement_determinant_rational_quartic")
    samples = [(m1+m0*Fraction(j, 16)).det() for j in range(5)]
    real_coefficients = _power_coefficients_from_samples([value.real for value in samples])
    imag_coefficients = _power_coefficients_from_samples([value.imag for value in samples])
    coefficients = [Complex(real_coefficients[j] if j < len(real_coefficients) else 0,
                            imag_coefficients[j] if j < len(imag_coefficients) else 0)
                    for j in range(max(len(real_coefficients), len(imag_coefficients)))]
    scalar = pivot.conjugate()**4
    scalar = Complex(_fraction(scalar.real), _fraction(scalar.imag))
    x0, x1 = (prepared["ux"][j, 1] for j in range(2))
    if x1.is_zero():
        value = m0.det()*x0**4
        input_branch = "zero_second_coordinate_original_fourth_power"
    else:
        if x1.imag.is_zero():
            density, _ = _retained_density_field(prepared)
            ratio = density[0, 1]/density[1, 1]
            fourth = density[1, 1]*density[1, 1]
            input_branch = "source_real_second_coordinate_density_identity"
        else:
            ratio, fourth = x0/x1, x1**4
            input_branch = "general_complex_second_coordinate_original_phase"
        value = Complex(0)
        for coefficient in reversed(coefficients):
            value = value*ratio+coefficient
        value *= fourth
    return ac.det()*scalar*value, dict(
        method="exact_rational_homogeneous_degree4_Schur_determinant",
        degree_at_most=4, rational_samples=5,
        input_branch=input_branch, original_column_phase_retained=True)


def source_complementary_gram(prepared, projector, original_columns, *, progress=None):
    """Evaluate the same original-column Gram in the smallest source field.

    The source output basis has the form of a Gaussian-rational matrix divided
    by one positive scalar square root.  Therefore B=P^H Y projector Y^H P is
    Gaussian rational.  The remaining two-dimensional compression is exactly
    sum_ab rho[b,a] B[a,b], rho=ux[:,1] ux[:,1]^H.  This cancels the spinor
    normalization before entering four-dimensional spectral arithmetic.
    """
    notify = progress if progress is not None else lambda event: None
    if all(key in prepared for key in ("original_proxy", "ux", "uy")):
        notify("selected_complement_rational_control_operator")
        uy = kron(prepared["uy"], eye(4))
        proxy = prepared["original_proxy"]
        operator = proxy.H @ uy @ projector @ uy.H @ proxy
        # This is an exact conversion and hence also an executable witness of
        # the source's rational-adjoint-action property; no rounding occurs.
        operator = _matrix(8, 8, lambda i, j:
                           Complex(_fraction(operator[i, j].real),
                                   _fraction(operator[i, j].imag)))
        notify("selected_complement_exact_control_compression")
        # Compact this two-dimensional coefficient field before introducing
        # the four-dimensional spectral extensions.  The normalized spinor
        # can contain inert radicals whose exact cancellations are simpler
        # in its rank-one density.  Original spinors and their phases remain
        # untouched for the polar factors and outer physical basis.
        notify("selected_complement_exact_density_compaction")
        density, density_evidence = _retained_density_field(prepared)
        result = zeros(4)
        for a in range(2):
            for b in range(2):
                block = _submatrix(operator, range(4*a, 4*a+4), range(4*b, 4*b+4))
                result = result+block*density[b, a]
        return result, dict(method="exact_rational_control_operator_and_rank1_compression",
                            control_operator_rational_by_exact_conversion=True,
                            spinor_field_cancelled_before_spectral_arithmetic=True,
                            density_exact_compaction=True,
                            density_common_field=density_evidence,
                            exact_entrywise_compaction=False)
    result = original_columns.H @ projector @ original_columns
    notify("selected_complement_exact_entry_compaction")
    result = compact_matrix(result)
    return result, dict(method="exact_original_column_projector_gram",
                        exact_entrywise_compaction=True)


def _power_coefficients_from_samples(values):
    """Exact Newton interpolation on j/16; coefficients stay algebraic."""
    divided = list(values)
    newton = [divided[0]]
    for degree in range(1, len(values)):
        divided = [(divided[j+1]-divided[j])*Fraction(16, degree)
                   for j in range(len(divided)-1)]
        newton.append(divided[0])
    power = [newton[-1]]
    for j in range(len(values)-2, -1, -1):
        power = _p_add(_p_mul(power, [Fraction(-j, 16), Fraction(1)]), [newton[j]])
    return _p_trim(power)


def first_path_polynomial_root(coordinates):
    """Original degree<=48 path polynomial and its first exact root in (0,1).

    ``coordinates(t)`` supplies the five entries of the *original* scaled
    symmetric traceless matrix in (5.45).  Every sample, interpolation operation,
    coefficient and selected root is exact.  This routine never rounds a
    coefficient and never replaces a root by an interval midpoint.
    """
    samples = [coordinates(Real(Fraction(j, 16))) for j in range(17)]
    polynomials = [_power_coefficients_from_samples([sample[k] for sample in samples])
                   for k in range(5)]
    a, b, d, e, f = polynomials
    ab = _p_add(a, b)
    determinant = _p_neg(_p_mul(_p_mul(a, b), ab))
    determinant = _p_add(determinant, _p_scale(_p_mul(_p_mul(d, e), f), 2))
    determinant = _p_add(determinant, _p_neg(_p_mul(a, _p_mul(f, f))))
    determinant = _p_add(determinant, _p_neg(_p_mul(b, _p_mul(e, e))))
    determinant = _p_add(determinant, _p_mul(ab, _p_mul(d, d)))
    determinant = _p_trim(determinant)
    if len(determinant) > 49:
        raise ExactSelectionError("original common-path determinant exceeds degree 48")
    if len(determinant) == 1 and _sign(determinant[0]) == 0:
        raise ExactSelectionError("opposite endpoints cannot give a zero path polynomial")
    if _sign(_p_eval(determinant, Real(0)))*_sign(_p_eval(determinant, Real(1))) >= 0:
        raise ExactSelectionError("original path endpoints do not have opposite signs")
    roots = real_roots(determinant)
    interior = [(root, multiplicity) for root, multiplicity in roots
                if root > Real(0) and root < Real(1)]
    if not interior:
        raise ExactSelectionError("opposite-sign exact polynomial has no interior real root")
    root, multiplicity = interior[0]
    if not is_polynomial_root(determinant, root):
        raise ExactSelectionError("selected root fails its original algebraic polynomial")
    # Retain an actual isolating interval for the selected root, including
    # arbitrarily close distinct roots.  A fixed display precision is not an
    # isolation proof.  Widening one floor cell avoids root endpoints without
    # any additional algebraic equality test.
    isolation_bits = 128
    next_root = interior[1][0] if len(interior) > 1 else Real(1)
    while True:
        cell = _coarse_real_interval(root, isolation_bits)
        unit = Fraction(1, 1 << isolation_bits)
        interval = (cell.lo-unit, cell.hi+unit)
        if interval[0] > 0 and interval[1] < 1 and Real(interval[1]) < next_root:
            break
        isolation_bits *= 2
    return root, dict(
        degree=len(determinant)-1, coefficients=tuple(Real(x) for x in determinant),
        coordinate_polynomials=tuple(tuple(Real(x) for x in poly) for poly in polynomials),
        interpolation_nodes=tuple(Fraction(j, 16) for j in range(17)),
        original_algebraic_coefficients_exact=True,
        original_root_membership_certificate=root_membership_witness(determinant, root),
        exact_algebraic_root_isolation=True, root_replaced_by_midpoint=False,
        selected_root=root, selected_root_multiplicity=multiplicity,
        selected_root_interval=tuple(_rational_text(x) for x in interval),
        selected_root_isolation_bits=isolation_bits,
        selected_root_interval_contains_no_other_root=True,
        number_of_distinct_interior_roots=len(interior))


def common_spectral_cut(ratios):
    """The 32-node moment-score tree and rational circle of §5.5."""
    if len(ratios) != 4:
        raise ValueError("one common cut requires four 4x4 ratios")
    # Only constant-accuracy scores are required by the source.  Keep these
    # calculations as directed rational intervals instead of building an
    # unnecessary exact compositum with every root of unity.
    cosine_eighth = sqrt((1+sqrt(Real(2))/2)/2)
    step_real = sqrt((1+cosine_eighth)/2)
    step_imag = sqrt((1-cosine_eighth)/2)
    bits = 128
    ident = _interval_matrix(eye(4))
    while True:
        ratio_intervals = [_interval_algebraic_matrix(ratio, bits) for ratio in ratios]
        powers = [ident for _ in ratios]
        moments = []
        for _ in range(1, 32):
            powers = [_im_round(_im_mul(power, _im_scale(ratio, -1)), bits)
                      for power, ratio in zip(powers, ratio_intervals)]
            moments.append(sum((_im_trace(power) for power in powers), ComplexInterval()).rounded(bits))
        step = ComplexInterval(_coarse_real_interval(step_real, bits),
                               _coarse_real_interval(step_imag, bits))
        nodes = [ComplexInterval(1)]
        for _ in range(31):
            nodes.append((nodes[-1]*step).rounded(bits))
        scores = []
        for node in nodes:
            nk, total = ComplexInterval(1), ComplexInterval()
            for k in range(1, 32):
                nk = (nk*node.conjugate()).rounded(bits)
                total = (total+(32-k)*nk*moments[k-1]).rounded(bits)
            scores.append(((512+2*total.real)/1024).rounded(bits))
        if max(score.width for score in scores) > Fraction(1, 1 << 17):
            bits *= 2
            continue
        choices, decisions = list(range(32)), []
        for bit in range(4, -1, -1):
            groups = [[j for j in choices if ((j >> bit) & 1) == value] for value in (0, 1)]
            intervals = [sum((scores[j] for j in group), RationalInterval())/len(group) for group in groups]
            chosen_group = min(range(2), key=lambda j: (intervals[j].midpoint, j))
            decisions.append(dict(bit=bit, group_average_intervals=[interval.to_json() for interval in intervals],
                                  selected_group=chosen_group))
            choices = groups[chosen_group]
        selected = choices[0]
        score_interval = scores[selected]
        if score_interval.hi >= Fraction(501, 1000):
            bits *= 2
            continue
        raw = nodes[selected].conjugate()
        # Exact signs of cos(2*pi*k/32); the quarter-turn ties choose +.
        sign = 1 if selected <= 8 or selected >= 24 else -1
        chart_interval = raw.imag/(1+sign*raw.real)
        grid = 1 << 16
        chart = _round_fraction(grid*chart_interval.midpoint)
        denominator = grid*grid+chart*chart
        zr = Fraction(sign*(grid*grid-chart*chart), denominator)
        zi = Fraction(2*grid*chart, denominator)
        dr, di = RationalInterval(zr)-raw.real, RationalInterval(zi)-raw.imag
        chord_square_upper = max(abs(dr.lo), abs(dr.hi))**2+max(abs(di.lo), abs(di.hi))**2
        if chord_square_upper >= Fraction(1, 1_000_000):
            bits *= 2
            continue
        zeta = Complex(zr, zi)
        return zeta, dict(method="32_node_moment_score_tree", chosen_node=selected,
                          arithmetic="directed_rational_interval_scores", working_bits=bits,
                          group_average_absolute_error_upper="1/262144",
                          node_score_interval=tuple(score_interval.to_json()),
                          decisions=decisions, rational_cut=zeta,
                          rational_rounding_chord_upper="1/1000",
                          proved_common_chord_separation_lower="1/20")


def _recover_candidate(candidate, progress=None, *, materialize_matrices=True):
    if "blocks" in candidate:
        return candidate
    if "reflection" not in candidate:
        recovered = recover_protected_csd(candidate["prepared"], progress=progress,
                                          materialize_matrices=materialize_matrices)
    else:
        original = _recover_candidate(candidate["parent"], progress=progress,
                                       materialize_matrices=materialize_matrices)
        recovered = dict(original)
        a0, a1, b0, b1 = original["blocks"]
        if candidate["reflection"] == "both":
            recovered["blocks"] = (a1, a0, b1, b0)
            recovered["relative"] = original["relative"].H
            recovered["right_relative_raw"] = original["right_relative_raw"].H
            if "left_phase_fourth_power" in original:
                recovered["left_phase_fourth_power"] = original["left_phase_fourth_power"].conjugate()
                recovered["right_phase_fourth_power"] = original["right_phase_fourth_power"].conjugate()
            if "raw_determinants" in original:
                d0, d1, d2, d3 = original["raw_determinants"]
                recovered["raw_determinants"] = d1, d0, d3, d2
        elif candidate["reflection"] == "input":
            permutation = _matrix(4, 4, lambda i, j: int(i+j == 3))
            recovered["blocks"] = (-a0 @ permutation, a1 @ permutation,
                                   permutation @ b1, -permutation @ b0)
            recovered["relative"] = -original["relative"]
            recovered["right_relative_raw"] = -original["right_relative_raw"].H
            if "left_phase_fourth_power" in original:
                recovered["left_phase_fourth_power"] = original["left_phase_fourth_power"]
                recovered["right_phase_fourth_power"] = original["right_phase_fourth_power"].conjugate()
            if "raw_determinants" in original:
                d0, d1, d2, d3 = original["raw_determinants"]
                recovered["raw_determinants"] = d0, d1, d3, d2
        else:
            raise ValueError("unknown source reflection")
        recovered["right_relative_evaluation"] = dict(
            original["right_relative_evaluation"],
            reflection=candidate["reflection"],
            reflection_identity=("H -> H^H" if candidate["reflection"] == "both"
                                 else "H -> -H^H"))
        if "right_kak_factorization" in original:
            old_factorization = original["right_kak_factorization"]
            action = old_factorization["positive_action"].H
            if candidate["reflection"] == "input":
                action = -action
            recovered["right_kak_factorization"] = dict(
                old_factorization, positive_action=action,
                proof=dict(old_factorization["proof"],
                           source_reflection=candidate["reflection"],
                           positive_scale_unchanged=True))
        if "phase_fourth_power_witness" in original:
            recovered["phase_fourth_power_witness"] = dict(
                original["phase_fourth_power_witness"],
                source_reflection=candidate["reflection"],
                left_fourth_power_transform=("conjugate" if candidate["reflection"] == "both"
                                            else "unchanged"),
                right_fourth_power_transform="conjugate")
        recovered["source_cross_reflection"] = candidate["reflection"]
    recovered.update(candidate)
    candidate.update(recovered)
    return candidate


def _reflect_both(candidate):
    j = Matrix([[0, -1], [1, 0]])
    return dict(reflection="both", parent=candidate, ux=candidate["ux"] @ j,
                uy=candidate["uy"] @ j, sign=-candidate["sign"],
                xi=6-candidate["xi"], z=1-candidate["z"])


def _reflect_input(candidate):
    j = Matrix([[0, -1], [1, 0]])
    return dict(reflection="input", parent=candidate, ux=candidate["ux"] @ j,
                uy=candidate["uy"], sign=candidate["sign"],
                xi=6-candidate["xi"], z=candidate["z"])


def _reconstruct(candidate):
    a0, a1, b0, b1 = candidate["blocks"]
    return (kron(candidate["uy"], eye(4)) @ block_diag(a0, a1) @ central_matrix(candidate["circles"])
            @ block_diag(b0, b1) @ kron(candidate["ux"].H, eye(4)))


class _Selected(Exception):
    def __init__(self, candidate):
        self.candidate = candidate


class Selector:
    """Manuscript parity search with proof-preserving dyadic stopping rules."""

    def __init__(self, proxy, p, progress=None, *, materialize_matrices=True):
        self.proxy, self.p, self.progress = proxy, p, progress
        self.materialize_matrices = bool(materialize_matrices)
        self.eta = Fraction(1, 1 << p)
        self.h = Fraction(1, 1 << (p+44))
        self.D = (1 << 26)*self.h
        self.rho, self.alpha, self.beta = self.D/256, self.eta/16, self.h/(1 << 32)
        self.family = AxisFamily(proxy, p)
        self.counts = dict(tables=0, markers=0, output_cuts=0, input_cuts=0,
                           exact_endpoint_recoveries=0, path_evaluations=0)

    def _notify(self, event):
        if self.progress is not None:
            self.progress(event, dict(self.counts))

    def make_candidate(self, z, xi):
        self.counts["markers"] += 1
        self._notify("coarse_marker")
        _, ux, uy = self.family.at(z, xi)
        prepared = prepare_protected_stack_from_axes(self.proxy, ux, uy, self.beta)
        self._notify("protected_stack_ready")
        marker = protected_marker(prepared["cross_matrix"], self.alpha)
        self._notify("coarse_marker_ready")
        candidate = dict(z=Fraction(z), xi=Fraction(xi), ux=ux, uy=uy,
                         prepared=prepared, sign=marker["sign"],
                         marker_evidence=marker["evidence"],
                         rational_marker=marker["rational_marker"],
                         source_endpoint_error_upper=self.D/16)
        if marker["small"]:
            raise _Selected(candidate)
        return candidate

    def get_region(self, table, region):
        if region.candidate is None:
            if region.reflected_from is not None:
                base_table, base_region = region.reflected_from
                region.candidate = _reflect_both(self.get_region(base_table, base_region))
            else:
                region.candidate = self.make_candidate(table.z, (region.lo+region.hi)/2)
        return region.candidate

    def crossing_candidates(self, table, left=Fraction(1), right=Fraction(5)):
        result = []
        for region in table.regions:
            a, b = max(left, region.lo), min(right, region.hi)
            if a >= b:
                continue
            if polynomial_one_sided_sign(table.ns, a, 1) != polynomial_one_sided_sign(table.ns, b, -1):
                result.append(self.get_region(table, region))
        return result

    def parity(self, table, left=Fraction(1), right=Fraction(5)):
        return sum(candidate["sign"] < 0 for candidate in self.crossing_candidates(table, left, right)) % 2

    def table(self, z):
        ns, evidence = self.family.cubic(z)
        table = root_table(ns, z, self.p)
        table.evidence.update(evidence)
        self.counts["tables"] += 1
        self._notify("root_table")
        return table

    def vertical(self, lo, hi, xi):
        a, b = polynomial_value(lo.ns, xi), polynomial_value(hi.ns, xi)
        if a == 0 or b == 0:
            raise ExactSelectionError("transverse edge endpoints must have nonzero cubic values")
        return self.make_candidate((lo.z+hi.z)/2, xi) if (a > 0) != (b > 0) else None

    def select(self):
        first = self.table(Fraction(0))
        last = RootTable(Fraction(1), (-first.ns[0], first.ns[1], -first.ns[2], first.ns[3]),
                         [RootRegion(6-region.hi, 6-region.lo, reflected_from=(first, region))
                          for region in reversed(first.regions)], dict(reflected_endpoint=True))
        lo, hi = first, last
        plo, phi = self.parity(lo), self.parity(hi)
        if plo == phi:
            raise ExactSelectionError("exact reflected endpoint parity failed")
        while hi.z-lo.z >= self.rho/(1 << 12):
            middle = self.table((lo.z+hi.z)/2)
            pm = self.parity(middle)
            if plo != pm:
                hi, phi = middle, pm
            else:
                lo, plo = middle, pm
            self.counts["output_cuts"] += 1
        left, right = Fraction(1), Fraction(5)
        lv = self.vertical(lo, hi, left)
        rv = _reflect_input(lv) if lv is not None else None
        if (plo+phi+(lv is not None and lv["sign"] < 0)+(rv is not None and rv["sign"] < 0)) % 2 != 1:
            raise ExactSelectionError("initial narrow-strip boundary parity failed")
        j = 0
        while right-left >= self.D/8:
            ceiling_log = j.bit_length()  # ceil(log2(j+1)), including j=0.
            delta = Fraction(1, 1 << (j+8+2*ceiling_log))
            middle = (left+right)/2
            cut = next((middle+k*delta for k in range(-3, 4)
                        if left < middle+k*delta < right
                        and polynomial_value(lo.ns, middle+k*delta) != 0
                        and polynomial_value(hi.ns, middle+k*delta) != 0), None)
            if cut is None:
                raise ExactSelectionError("source seven-point input-cut theorem failed")
            cv = self.vertical(lo, hi, cut)
            parity = (self.parity(lo, left, cut)+self.parity(hi, left, cut)
                      +(lv is not None and lv["sign"] < 0)+(cv is not None and cv["sign"] < 0)) % 2
            if parity:
                right, rv = cut, cv
            else:
                left, lv = cut, cv
            j += 1
            self.counts["input_cuts"] += 1
        candidates = (self.crossing_candidates(lo, left, right)+self.crossing_candidates(hi, left, right)
                      +[candidate for candidate in (lv, rv) if candidate is not None])
        negatives = [candidate for candidate in candidates if candidate["sign"] < 0]
        positives = [candidate for candidate in candidates if candidate["sign"] > 0]
        if not negatives or not positives:
            raise ExactSelectionError("final exact rectangle lacks opposite markers")
        return self.common_path(negatives[0], positives[0])

    def common_path(self, left, right):
        left = _recover_candidate(left, self._notify, materialize_matrices=self.materialize_matrices)
        right = dict(_recover_candidate(right, self._notify,
                                         materialize_matrices=self.materialize_matrices))
        self.counts["exact_endpoint_recoveries"] += 2
        a0, a1, b0, b1 = right["blocks"]
        overlap_y = (_column(left["uy"], 0).H @ _column(right["uy"], 0))[0, 0]
        overlap_x = (_column(left["ux"], 0).H @ _column(right["ux"], 0))[0, 0]
        if overlap_y.is_zero() or overlap_x.is_zero():
            raise ExactSelectionError("selected nearby spinor columns have zero overlap")
        dy = overlap_y.conjugate()/sqrt(_abs2(overlap_y))
        dx = overlap_x.conjugate()/sqrt(_abs2(overlap_x))
        right["uy"] = right["uy"] @ _diagonal([dy, dy.conjugate()])
        right["ux"] = right["ux"] @ _diagonal([dx, dx.conjugate()])
        right["blocks"] = (a0*dy.conjugate(), a1*dy, b0*dx, b1*dx.conjugate())
        a00, a01, b00, b01 = left["blocks"]
        a10, a11, b10, b11 = right["blocks"]
        ratios = [a00.H @ a10, a01.H @ a11, b00 @ b10.H, b01 @ b11.H]
        zeta, cut_evidence = common_spectral_cut(ratios)

        def flow(ratio, t):
            v = ratio*zeta
            numerator = eye(4)*(1-t)+v*(1+t)
            denominator = eye(4)*(1+t)+v*(1-t)
            return numerator @ denominator.inverse()*zeta.conjugate()

        def frames(t, all_frames=False):
            self.counts["path_evaluations"] += 1
            aa0, aa1 = a00 @ flow(ratios[0], t), a01 @ flow(ratios[1], t)
            if not all_frames:
                return aa0, aa1
            return aa0, aa1, flow(ratios[2], t).H @ b00, flow(ratios[3], t).H @ b01

        def coordinates(t):
            aa0, aa1 = frames(t)
            half_denominators = [(eye(4)*(1+t)+ratios[j]*(zeta*(1-t)))*Fraction(1, 2)
                                 for j in (0, 1)]
            scale = _abs2(half_denominators[0].det()*half_denominators[1].det())
            g = left_invariant(aa1 @ aa0.H)*scale
            return tuple(g[i, j].real for i, j in ((0, 0), (1, 1), (0, 1), (0, 2), (1, 2)))

        parameter, path_evidence = first_path_polynomial_root(coordinates)
        blocks = frames(parameter, True)
        relative = blocks[1] @ blocks[0].H
        if not left_invariant(relative).det().is_zero():
            raise ExactSelectionError("selected original common-path root does not have det G=0")
        raw_determinants = [block.det() for block in blocks]
        determinant = raw_determinants[0]*raw_determinants[1]*raw_determinants[2]*raw_determinants[3]
        blocks = (*blocks[:3], blocks[3] @ _diagonal([1, 1, 1, determinant.conjugate()]))
        raw_determinants[3] = (raw_determinants[0]*raw_determinants[1]*raw_determinants[2]).conjugate()
        path_evidence.update(cut=cut_evidence, common_parameter_for_all_four_frames=True,
                             exact_zero_marker=True, source_endpoint_cross_matrices=(left.get("cross_matrix"), right.get("cross_matrix")))
        candidate = dict(left)
        final_right_relative = blocks[2].H @ blocks[3]
        candidate.update(blocks=blocks, relative=relative, sign=0, path_evidence=path_evidence,
                         right_relative_raw=final_right_relative,
                         right_kak_factorization=dict(
                             positive_action=final_right_relative,
                             positive_scale_factors=(), positive_scale_square=Real(1),
                             proof=dict(method="unit_positive_scale_of_literal_final_path_frames",
                                        endpoint_factorization_reused=False,
                                        identity="positive_action = right_relative_raw")),
                         right_relative_evaluation=dict(
                             method="exact_selected_common_path_final_frames_product",
                             endpoint_correlated_expression_reused=False,
                             original_last_column_correction_preserved=True,
                             proof_status="evaluated_literal_final_frame_product"),
                         left_phase_fourth_power=raw_determinants[0]*raw_determinants[1].conjugate(),
                         right_phase_fourth_power=raw_determinants[2]*raw_determinants[3].conjugate(),
                         phase_fourth_power_witness=dict(
                             method="exact_final_common_path_determinant_products",
                             endpoint_cancelled_power_reused=False,
                             left_identity="d0 conjugate(d1)",
                             right_identity="d2 conjugate(d3)"),
                         raw_determinants=tuple(raw_determinants),
                         source_selected_error_upper=7201*self.D)
        return candidate


def select_compatible_csd(proxy, epsilon="1e-8", kak=None, *, progress=None,
                          verify_adjustment=False, verify_factor_determinants=False,
                          materialize_matrices=None, verify_phase_substitution=False):
    """Return exact balanced shared data for the original three--two--three recovery.

    ``proxy`` must be an exact Gaussian-rational SU(8) matrix.  The optional KAK
    callback is the exact implementation from ``exact_algebra``.  Without it,
    the small-marker result carries the proved m<=alpha condition for the left
    recovery to resolve; it never guesses a quaternion or Cartan branch.

    Dense diagnostic matrices are materialized by default only when the exact
    adjustment check is requested.  ``materialize_matrices=True`` requests
    them explicitly.  The selected factorization, all scalar branch decisions
    and output gates are identical in either mode.
    """
    epsilon = epsilon if isinstance(epsilon, Fraction) else Fraction(str(epsilon))
    if not 0 < epsilon < 1:
        raise ValueError("require 0 < epsilon < 1")
    if not isinstance(proxy, Matrix):
        proxy = Matrix(proxy)
    if (proxy.rows, proxy.cols) != (8, 8):
        raise ValueError("8x8 proxy required")
    if proxy.H @ proxy != eye(8) or proxy.det() != Complex(1):
        raise ValueError("exact SU(8) proxy required")
    p = _ceil_log2_reciprocal(epsilon)
    if materialize_matrices is None:
        materialize_matrices = bool(verify_adjustment)
    if verify_adjustment:
        materialize_matrices = True
    selector = Selector(proxy, p, progress=progress,
                        materialize_matrices=materialize_matrices)
    try:
        candidate = selector.select()
        outcome = "opposite_markers_common_path"
    except _Selected as found:
        candidate = _recover_candidate(found.candidate, selector._notify,
                                         materialize_matrices=materialize_matrices)
        selector.counts["exact_endpoint_recoveries"] += 1
        outcome = "small_marker"
    selected = _reconstruct(candidate) if materialize_matrices else None
    raw = candidate["blocks"]
    # The determinant-one last-column correction has already been performed.
    # Reuse its scalar witnesses rather than re-expanding determinants after
    # division by fourth-root phases: det(A/z)=det(A)/z**4 exactly.
    raw_determinants = candidate["raw_determinants"]
    phases = []
    phase_root_proofs = []
    for index, value in enumerate(raw_determinants[:3]):
        selector._notify(f"selected_phase_{index}_first_square_root")
        first_root, first_proof = _circle_sqrt_constructor(
            value, unit_premise="determinant_of_constructed_unitary_four_dimensional_side")
        selector._notify(f"selected_phase_{index}_second_square_root")
        second_root, second_proof = _circle_sqrt_constructor(
            first_root, unit_premise="preceding_exact_signed_radical_constructor")
        phases.append(second_root)
        phase_root_proofs.append(dict(block_index=index, exponent=4,
                                      proof_status="proved_by_constructor_identity",
                                      square_root_steps=(first_proof, second_proof)))
    phases.append((phases[0]*phases[1]*phases[2]).conjugate())
    selector._notify("selected_phase_normalized_blocks")
    qs = tuple(a*z.conjugate() for a, z in zip(raw, phases))
    selector._notify("selected_phase_identity_verification")
    literal_phase_check = bool(verify_phase_substitution or verify_adjustment or verify_factor_determinants)
    if literal_phase_check and any(phases[j]**4 != raw_determinants[j] for j in range(3)):
        raise ExactSelectionError("exact linked determinant-root scalar identities failed")
    selector._notify("selected_phase_identity_ready")
    if verify_factor_determinants and any(q.det() != Complex(1) for q in qs):
        raise ExactSelectionError("exact linked SU(4) determinant phases failed")
    budget = 5*selector.eta/128
    error_square = None
    if verify_adjustment:
        error_square = squared_frobenius(selected-proxy)
        if error_square > Real(budget*budget):
            raise ExactSelectionError("exact selected-matrix adjustment exceeds source budget")
    selector._notify("selected_compact_linked_left_phase_ratio")
    left_phase_ratio, left_phase_evidence = _compact_linked_phase_ratio(
        phases[0], phases[1], candidate["left_phase_fourth_power"],
        identity_witness=candidate["phase_fourth_power_witness"],
        verify_identity=literal_phase_check)
    selector._notify("selected_compact_linked_right_phase_ratio")
    right_phase_ratio, right_phase_evidence = _compact_linked_phase_ratio(
        phases[2], phases[3], candidate["right_phase_fourth_power"],
        identity_witness=candidate["phase_fourth_power_witness"],
        verify_identity=literal_phase_check)
    left_relative = candidate["relative"]*left_phase_ratio
    left_kak = None
    if kak is not None:
        left_kak = kak(left_relative)
    right_relative = candidate["right_relative_raw"]*right_phase_ratio
    raw_factorization = candidate["right_kak_factorization"]
    right_factorization = dict(
        raw_factorization,
        positive_action=raw_factorization["positive_action"]*right_phase_ratio,
        unphased_positive_action=raw_factorization["positive_action"],
        unit_phase=right_phase_ratio,
        proof=dict(raw_factorization["proof"],
                   linked_phase_preserved="z2 conjugate(z3)",
                   identity="positive_action = product(positive_scale_factors) * right_relative",
                   unphased_identity="unit_phase * unphased_positive_action = positive_action",
                   unit_phase_identity="retained_compact_linked_phase_has_exact_unit_modulus",
                   unit_phase_used_in_signs_but_canceled_from_squared_magnitudes=True,
                   scale_square_identity="positive_scale_square = product(positive_scale_factors)^2"))
    right_evidence = dict(candidate["right_relative_evaluation"],
                          linked_phase_factor="z2 * conjugate(z3)",
                          normalized_SU4_relative=True)
    if verify_adjustment or verify_factor_determinants:
        if right_relative != qs[2].H @ qs[3]:
            raise ExactSelectionError("normalized correlated right relative changed Q2^H Q3")
        right_evidence["normalized_expanded_matrix_equality_checked"] = True
    else:
        right_evidence["normalized_expanded_matrix_equality_checked"] = False
    return dict(
        raw_blocks=raw, raw_determinants=raw_determinants,
        Q=qs, Q0=qs[0], Q1=qs[1], Q2=qs[2], Q3=qs[3], phases=tuple(phases),
        circles=tuple(candidate["circles"]), ux=candidate["ux"], uy=candidate["uy"],
        outer_input=candidate["ux"], outer_output=candidate["uy"],
        selected_matrix=selected, original_proxy=proxy,
        exact_left_relative=candidate["relative"], left_kak=left_kak,
        left_relative=left_relative, left_phase_ratio=left_phase_ratio,
        right_phase_ratio=right_phase_ratio,
        right_relative=right_relative,
        right_kak_factorization=right_factorization,
        p=p, eta=selector.eta, alpha=selector.alpha,
        adjustment_frobenius_squared=error_square,
        adjustment_frobenius_upper=(selector.D/16 if outcome == "small_marker" else 7201*selector.D),
        adjustment_budget=budget, correction_range_proved=(outcome == "small_marker"),
        evidence=dict(source_sections="3--5,13,14.1--14.3", outcome=outcome,
                      axis_branch=selector.family.branch, counts=selector.counts,
                      integer_polynomial_tables_exact=True,
                      rounded_marker_thresholds_exact=True,
                      matrix_arithmetic_interval_certified=True,
                      exact_real_algebraic_recovery=True,
                      phase_link_exact=True, su4_determinants_exact=True,
                      determinant_root_scalar_identities_checked=literal_phase_check,
                      determinant_root_scalar_identities_proved=True,
                      determinant_root_scalar_identity_proof="proved_by_constructor_identity",
                      phase_root_proofs=phase_root_proofs,
                      dense_normalized_factor_determinants_checked=verify_factor_determinants,
                      dense_selected_matrix_materialized=bool(materialize_matrices),
                      source_budget_by_constructive_bounds=True,
                      exact_adjustment_comparison_performed=verify_adjustment,
                      csd_evaluation=candidate.get("csd_evaluation"),
                      right_relative=right_evidence,
                      compact_left_phase_ratio=left_phase_evidence,
                      compact_right_phase_ratio=right_phase_evidence,
                      marker=candidate.get("marker_evidence"),
                      path=candidate.get("path_evidence")))

