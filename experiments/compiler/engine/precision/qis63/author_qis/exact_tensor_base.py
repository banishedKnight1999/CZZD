"""Selected tensor fields with an exact full-degree witness.

Let K=Q(theta) have degree n, and let beta be a selected real root of its
irreducible rational polynomial of degree m.  If the exact selected number
theta+beta has degree n*m, then

    n*m <= [K(beta):Q] <= n*m.

Both inequalities are therefore equalities.  In particular beta's original
minimal polynomial is irreducible over K, and K[T]/P_beta is a field whose
evaluation T -> beta is injective.  This is the only acceptance condition
used here.  A smaller sum degree is inconclusive and returns None, allowing
the existing complete primitive-field construction to remain the fallback.

Native coefficients remain elements of the original K.  No old coefficient
is evaluated in a new n*m-degree primitive.  Polynomial Euclid provides
exact inverses; an exact nonzero reduced coefficient vector is a legitimate
nonzero test only because the full-degree condition was proved first.

The domain and its elements are Python adapters, not FLINT gr_elem objects.
This module intentionally has no ``field``/``theta`` single-primitive facade.
It may be used as the coefficient context of SelectedQuadraticTower, but
must not enter existing low-level nf_elem/ctypes coefficient readers.
"""
from __future__ import annotations

from fractions import Fraction

from . import exact_scalar as scalar
from .exact_joint import JointRealField
from .exact_numberfield import _q, _minpoly, _signature
from .integer_io import integer_text


def _trim(values):
    values = list(values)
    while values and values[-1].is_zero():
        values.pop()
    return tuple(values)


class _TensorDomain:
    """Explicitly owned polynomial quotient, with guarded native coercion."""

    def __init__(self, owner):
        self.owner = owner
        self.coefficient_domain = owner.original_base.domain
        self._zero = self.coefficient_domain(0)
        self._one = self.coefficient_domain(1)
        self.modulus = tuple(self.coefficient_domain(_q(value))
                             for value in owner.monic_minimal_polynomial)
        self.relative_degree = len(self.modulus)-1

    def _coefficient(self, value):
        if isinstance(value, bool) or isinstance(value, (float, complex)):
            raise TypeError('Tensor coefficients must be exact integers, rationals or original-field elements')
        if isinstance(value, int):
            return self.coefficient_domain(scalar._domain_integer(scalar._backend.ZZ, value))
        if isinstance(value, Fraction):
            return self.coefficient_domain(_q(value))
        if isinstance(value, scalar._backend.gr_elem):
            parent = value.parent()
            if parent is self.coefficient_domain:
                return value
            if parent is scalar._backend.QQ or parent is scalar._backend.ZZ:
                return self.coefficient_domain(value)
            raise ValueError('Tensor coefficients belong to a different native field context')
        raise TypeError('Unsupported tensor coefficient type')

    def __call__(self, value=0):
        if isinstance(value, TensorElement):
            if value.parent() is not self:
                raise ValueError('Cannot mix distinct selected tensor domains')
            return value
        return self._element((self._coefficient(value),))

    def polynomial(self, coefficients):
        """Interpret ascending coefficients in the retained original field."""
        return self._element(tuple(self._coefficient(value) for value in coefficients))

    def gen(self):
        return self._element((self._zero, self._one))

    def _element(self, values):
        return TensorElement(self, self._reduce(values))

    def _add(self, left, right):
        size = max(len(left), len(right))
        return _trim((left[i] if i < len(left) else self._zero)
                     +(right[i] if i < len(right) else self._zero)
                     for i in range(size))

    def _neg(self, values):
        return tuple(-value for value in values)

    def _sub(self, left, right):
        return self._add(left, self._neg(right))

    def _multiply(self, left, right):
        if not left or not right:
            return ()
        values = [self._zero]*(len(left)+len(right)-1)
        for i, first in enumerate(left):
            if first.is_zero():
                continue
            for j, second in enumerate(right):
                if not second.is_zero():
                    values[i+j] = values[i+j]+first*second
        return _trim(values)

    def _reduce(self, values):
        values = list(_trim(values))
        m = self.relative_degree
        while len(values) > m:
            leading = values[-1]
            offset = len(values)-m-1
            if not leading.is_zero():
                for j in range(m):
                    values[offset+j] = values[offset+j]-leading*self.modulus[j]
            values.pop()
            while values and values[-1].is_zero():
                values.pop()
        return tuple(values)

    def _divmod_polynomials(self, dividend, divisor):
        """Euclidean division over the unchanged exact coefficient field K."""
        dividend, divisor = list(_trim(dividend)), _trim(divisor)
        if not divisor:
            raise ZeroDivisionError('Exact zero polynomial divisor')
        if len(dividend) < len(divisor):
            return (), tuple(dividend)
        quotient = [self._zero]*(len(dividend)-len(divisor)+1)
        while dividend and len(dividend) >= len(divisor):
            offset = len(dividend)-len(divisor)
            factor = dividend[-1]/divisor[-1]
            quotient[offset] = factor
            for j, value in enumerate(divisor):
                dividend[offset+j] = dividend[offset+j]-factor*value
            while dividend and dividend[-1].is_zero():
                dividend.pop()
        return _trim(quotient), tuple(dividend)

    def inverse(self, value):
        value = self(value)
        if value.is_zero():
            raise ZeroDivisionError('Zero in the proved selected tensor field')
        # r0 = P, r1 = a; t0 = 0, t1 = 1 retain the coefficient of a.
        first, second = self.modulus, value.coefficients
        old_coefficient, coefficient = (), (self._one,)
        while second:
            quotient, remainder = self._divmod_polynomials(first, second)
            first, second = second, remainder
            old_coefficient, coefficient = coefficient, self._sub(
                old_coefficient, self._multiply(quotient, coefficient))
        if len(first) != 1 or first[0].is_zero():
            raise ArithmeticError('The full-degree field witness contradicts a nonconstant gcd')
        inverse = self._element(tuple(item/first[0] for item in old_coefficient))
        if (value*inverse) != self(1):
            raise ArithmeticError('Exact polynomial Euclid inverse identity failed')
        return inverse


class TensorElement:
    """Canonical degree-less-than-m polynomial with original K coefficients."""
    __slots__ = ('_domain', 'coefficients')
    __hash__ = None

    def __init__(self, domain, coefficients):
        self._domain, self.coefficients = domain, tuple(coefficients)

    def parent(self):
        return self._domain

    def is_zero(self):
        return not self.coefficients

    def is_one(self):
        return self == 1

    def __bool__(self):
        return not self.is_zero()

    def __eq__(self, other):
        try:
            other = self._domain(other)
        except (TypeError, ValueError):
            return False
        return self.coefficients == other.coefficients

    def __neg__(self):
        return self._domain._element(self._domain._neg(self.coefficients))

    def __add__(self, other):
        other = self._domain(other)
        return self._domain._element(self._domain._add(self.coefficients, other.coefficients))

    __radd__ = __add__

    def __sub__(self, other):
        return self+-self._domain(other)

    def __rsub__(self, other):
        return self._domain(other)+-self

    def __mul__(self, other):
        other = self._domain(other)
        return self._domain._element(self._domain._multiply(self.coefficients, other.coefficients))

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self*self._domain.inverse(other)

    def __rtruediv__(self, other):
        return self._domain(other)*self._domain.inverse(self)

    def __pow__(self, exponent):
        if type(exponent) is not int:
            raise TypeError('An exact tensor power requires an integer exponent')
        if exponent < 0:
            return self._domain.inverse(self)**(-exponent)
        result, power = self._domain(1), self
        while exponent:
            if exponent & 1:
                result = result*power
            exponent >>= 1
            if exponent:
                power = power*power
        return result

    def inverse(self):
        return self._domain.inverse(self)

    def sign(self):
        return self._domain.owner.sign(self)

    def __repr__(self):
        return f'TensorElement(relative_degree={self._domain.relative_degree}, coefficients={len(self.coefficients)})'


class SelectedTensorBase:
    """Exact coefficient context, guarded by a full product degree.

    Construction is via ``try_create``.  It returns None for a nonfull sum
    degree, even when a different primitive could prove linear disjointness.
    Such a result is inconclusive and is never reported as nonmembership.
    ``field`` is deliberately absent: this context is not a single NF domain.
    """

    def __init__(self, *args, **kwargs):
        raise TypeError('Use SelectedTensorBase.try_create for the exact degree guard')

    @classmethod
    def try_create(cls, original_base, beta, *, progress=None):
        if not isinstance(original_base, JointRealField):
            raise TypeError('The tensor fast path requires an original JointRealField context')
        if isinstance(beta, (bool, float, complex)):
            raise TypeError('The selected external generator must be exact and real')
        if isinstance(beta, scalar._backend.qqbar):
            if beta.parent() is not scalar._backend.QQbar and beta.parent() is not scalar._backend.AA:
                raise ValueError('A raw selected generator must belong to the pinned QQbar/AA domain')
            beta = scalar._qq(beta)
        else:
            beta = scalar._qq(scalar.Real(beta)._v)
        if not scalar._backend.libflint.qqbar_is_real(beta._ref):
            raise ValueError('The selected tensor generator must be real')
        theta = (original_base.field.theta if original_base.field is not None
                 else scalar._backend.QQbar(0))
        n, m = original_base.degree, len(_minpoly(beta)[0])-1
        if len(_minpoly(theta)[0])-1 != n:
            raise ArithmeticError('The original field degree disagrees with its selected primitive')
        if progress is not None:
            progress('tensor_degree_witness_started', {'original_degree':n, 'external_degree':m})
        candidate = theta+beta
        degree = len(_minpoly(candidate)[0])-1
        accepted = degree == n*m
        if progress is not None:
            progress('tensor_degree_witness_completed', {
                'original_degree':n, 'external_degree':m, 'sum_degree':degree,
                'required_product_degree':n*m, 'accepted':accepted,
                'not_full_is_inconclusive':not accepted})
        if not accepted:
            return None
        self = object.__new__(cls)
        self.original_base = original_base
        self.selected_external = beta
        self.original_degree, self.relative_degree, self.degree = n, m, n*m
        self.progress = progress if progress is not None else original_base.progress
        polynomial, root_index = _minpoly(beta)
        self.monic_minimal_polynomial = tuple(Fraction(c, polynomial[-1]) for c in polynomial)
        self.domain = _TensorDomain(self)
        self.generator = self.domain.gen()
        self.values = {name:self.domain(value) for name,value in original_base.values.items()}
        self._selected_external_scalar = None
        self.evidence = {
            'method':'selected_tensor_field_after_exact_full_product_degree',
            'representation':'K[T]/P_beta with original native K coefficients',
            'original_field_degree':n, 'external_minimal_polynomial_degree':m,
            'selected_sum_degree':degree, 'field_degree':n*m,
            'full_product_degree_checked_exactly':True,
            'external_polynomial_irreducible_over_original_field_proved':True,
            'selected_evaluation_injective_proved':True,
            'native_coefficient_zero_is_selected_zero':True,
            'original_base_coefficients_transferred_by_constant_inclusion':True,
            'primitive_horner_coefficient_transfer_used':False,
            'selected_external_root_index':root_index,
            'selected_external_minimal_polynomial':[integer_text(c) for c in polynomial],
            'selected_sum_minimal_polynomial':[integer_text(c) for c in _minpoly(candidate)[0]],
            'selected_sum_root_index':_minpoly(candidate)[1],
            'polynomial_coefficient_encoding':'canonical_decimal_integer_strings',
            'selected_embeddings':'original theta and original beta, both retained exactly',
            'division':'finite polynomial extended Euclid over original exact K',
            'sign':'exact canonical zero, then adaptive directed Acb separation',
            'approximate_values_used':False,
            'single_native_primitive_facade_exposed':False,
        }
        return self

    def raw(self, value):
        """Complete exact QQbar fallback in the original selected embedding."""
        value = self.domain(value)
        result = scalar._backend.QQbar(0)
        for coefficient in reversed(value.coefficients):
            result = result*self.selected_external+self.original_base.raw(coefficient)
        return result

    def export(self, value):
        """Retain both exact generators in Calcium; canonicalize in QQbar."""
        value = self.domain(value)
        if scalar._CA is None:
            return scalar.Real._from_raw(self.raw(value), checked=True)
        if self._selected_external_scalar is None:
            self._selected_external_scalar = scalar.Real._from_raw(self.selected_external, checked=True)
        result = scalar.Real(0)
        for coefficient in reversed(value.coefficients):
            result = result*self._selected_external_scalar+self.original_base.export(coefficient)
        return result

    def sign(self, value):
        """Total selected real sign; no cutoff or approximate zero decision."""
        value = self.domain(value)
        if value.is_zero():
            return 0
        bits = 64
        # Coefficients keep their original low-degree selected field. This
        # expansion is outside the precision loop, and no new primitive is
        # constructed merely to request directed enclosing balls.
        coefficients = tuple(self.original_base.export(c) for c in value.coefficients)
        while True:
            context = scalar._backend.ComplexField_acb(prec=bits)
            try:
                beta_ball = context(self.selected_external)
                total = context(0)
                for coefficient in reversed(coefficients):
                    total = total*beta_ball+context(coefficient._v)
                real = total.re()
                if real > 0:
                    return 1
                if real < 0:
                    return -1
            except scalar._UNDECIDED:
                pass
            # Reduced nonzero is selected nonzero by the full-degree proof.
            # Exact algebraic enclosure convergence therefore terminates.
            bits *= 2


def try_tensor_base(original_base, beta, *, progress=None):
    return SelectedTensorBase.try_create(original_base, beta, progress=progress)
