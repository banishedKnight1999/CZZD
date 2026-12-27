"""Selected positive quadratic towers with total exact real predicates.

A formal radical extension need not be a field: a selected root can already
belong to its predecessor. This implementation never infers nonzero from a
nonzero coefficient vector. For A+B*sqrt(D), D>0, opposite signs reduce the
exact sign to sign(A)*sign(A*A-B*B*D); equal signs determine it directly.
The same identity handles division when the conjugate vanishes. Every
recursive predicate descends one tower level, so it terminates in the
existing selected number field without factoring or a numerical tolerance.
"""
from __future__ import annotations

from fractions import Fraction
from . import exact_scalar as s
from .exact_numberfield import _q


class SelectedQuadraticTower:
    """Exact nested positive roots over a ``JointRealField`` context."""
    def __init__(self, base, *, progress=None):
        self.base = base
        self.progress = progress if progress is not None else base.progress
        self.radicands = []
        self.names = []
        self._exported_roots = []
        self._raw_roots = []
        self.zero_coefficient, self.one_coefficient = base.domain(0), base.domain(1)

    def _event(self, event, **data):
        if self.progress is not None:
            self.progress(event, data)

    def __call__(self, value):
        if isinstance(value, TowerElement):
            if value.tower is not self:
                raise ValueError('Different selected quadratic towers')
            return value
        if isinstance(value, (float, complex)):
            raise TypeError('Selected exact tower inputs cannot be binary floating-point values')
        return self._element((self.base.domain(_q(value) if isinstance(value, Fraction) else value),))

    constant = __call__

    def _trim(self, coefficients):
        coefficients = tuple(coefficients)
        while len(coefficients) > 1:
            half = len(coefficients)//2
            if any(not value.is_zero() for value in coefficients[half:]):
                break
            coefficients = coefficients[:half]
        return coefficients

    def _element(self, coefficients, square_hint=None):
        return TowerElement(self, self._trim(coefficients), square_hint=square_hint)

    def _pad(self, coefficients, size):
        return tuple(coefficients)+(self.zero_coefficient,)*(size-len(coefficients))

    def _add(self, a, b):
        size = max(len(a), len(b))
        a, b = self._pad(a, size), self._pad(b, size)
        return self._trim(tuple(x+y for x, y in zip(a, b)))

    def _neg(self, a):
        return tuple(-x for x in a)

    def _sub(self, a, b):
        return self._add(a, self._neg(b))

    def _formal_zero(self, a):
        return all(x.is_zero() for x in a)

    def _mul(self, a, b):
        if self._formal_zero(a) or self._formal_zero(b):
            return (self.zero_coefficient,)
        if len(a) == 1:
            return self._trim(tuple(a[0]*x for x in b))
        if len(b) == 1:
            return self._trim(tuple(x*b[0] for x in a))
        size = max(len(a), len(b))
        a, b = self._pad(a, size), self._pad(b, size)
        half, level = size//2, size.bit_length()-2
        a0, a1 = self._trim(a[:half]), self._trim(a[half:])
        b0, b1 = self._trim(b[:half]), self._trim(b[half:])
        ac, bd = self._mul(a0, b0), self._mul(a1, b1)
        low = self._add(ac, self._mul(bd, self.radicands[level]))
        high = self._add(self._mul(a0, b1), self._mul(a1, b0))
        return self._trim(self._pad(low, half)+self._pad(high, half))

    def _sign(self, coefficients):
        coefficients = self._trim(coefficients)
        if self._formal_zero(coefficients):
            return 0
        if len(coefficients) == 1:
            return self.base.sign(coefficients[0])
        half = len(coefficients)//2
        a, b = self._trim(coefficients[:half]), self._trim(coefficients[half:])
        sign_a, sign_b = self._sign(a), self._sign(b)
        if sign_b == 0:
            return sign_a
        if sign_a == 0:
            return sign_b
        if sign_a == sign_b:
            return sign_a
        d = self.radicands[len(coefficients).bit_length()-2]
        norm = self._sub(self._mul(a, a), self._mul(self._mul(b, b), d))
        return sign_a*self._sign(norm)

    def _inverse(self, coefficients):
        coefficients = self._trim(coefficients)
        if len(coefficients) == 1:
            if coefficients[0].is_zero():
                raise ZeroDivisionError('Zero in the selected exact base field')
            return (self.one_coefficient/coefficients[0],)
        half = len(coefficients)//2
        a, b = self._trim(coefficients[:half]), self._trim(coefficients[half:])
        sign_b = self._sign(b)
        if sign_b == 0:
            return self._inverse(a)
        d = self.radicands[len(coefficients).bit_length()-2]
        norm = self._sub(self._mul(a, a), self._mul(self._mul(b, b), d))
        if self._sign(norm) == 0:
            sign_a = self._sign(a)
            if sign_a == 0 or sign_a != sign_b:
                raise ZeroDivisionError('Zero selected value in a reducible radical extension')
            # A and B sqrt(D) have the same sign and the same square,
            # hence their sum equals 2A even though its conjugate is zero.
            return self._inverse(self._add(a, a))
        inverse_norm = self._inverse(norm)
        low, high = self._mul(a, inverse_norm), self._neg(self._mul(b, inverse_norm))
        return self._trim(self._pad(low, half)+self._pad(high, half))

    def sign(self, value):
        return self._sign(self(value).coefficients)

    def sqrt(self, value, *, name=None):
        """The exact nonnegative selected root; zero creates no extension."""
        value = self(value)
        direction = value.sign()
        if direction < 0:
            raise ValueError('A selected real square root has negative radicand')
        if direction == 0:
            return self(0)
        if value.square_hint is not None:
            return abs(value.square_hint)
        if value.coefficients == (self.one_coefficient,):
            return self(1)
        for index, existing in enumerate(self.radicands):
            # Reuse an identical formal expression without a membership
            # search. Related but different expressions remain fully valid.
            if self._trim(existing) == value.coefficients:
                result = [self.zero_coefficient]*(1 << (index+1))
                result[1 << index] = self.one_coefficient
                return self._element(result)
        index = len(self.radicands)
        self.radicands.append(self._pad(value.coefficients, 1 << index))
        self.names.append(name or 'positive_root_'+str(index))
        result = [self.zero_coefficient]*(1 << (index+1))
        result[1 << index] = self.one_coefficient
        self._event('selected_quadratic_root_adjoined', index=index,
                    name=self.names[-1], radicand_sign_verified=1)
        return self._element(result)

    def _evaluate(self, coefficients, roots, coefficient_export):
        result = coefficient_export(self.zero_coefficient)
        for mask, coefficient in enumerate(coefficients):
            if coefficient.is_zero():
                continue
            term = coefficient_export(coefficient)
            for index, root in enumerate(roots):
                if mask & (1 << index):
                    term = term*root
            result = result+term
        return result

    def _ensure_raw_roots(self, needed):
        """Reuse the identical selected roots after a verified base extension."""
        if needed>len(self.radicands):
            raise ValueError('A canonical export refers to an absent selected root')
        while len(self._raw_roots) < needed:
            index = len(self._raw_roots)
            source=getattr(self,'_canonical_root_source',None)
            if source is not None and index<len(source.radicands):
                # Only the verified base-extension constructor installs this
                # cache source. Its ordered positive roots are exactly these
                # roots, evaluated over the smaller original selected base.
                source._ensure_raw_roots(index+1)
                self._raw_roots.append(source._raw_roots[index])
            else:
                radicand = self._evaluate(self.radicands[index], self._raw_roots, self.base.raw)
                self._raw_roots.append(radicand.sqrt())

    def raw(self, value):
        """Exact canonical export when a backend minimal polynomial is needed."""
        value = self(value)
        needed = len(value.coefficients).bit_length()-1
        self._ensure_raw_roots(needed)
        return self._evaluate(value.coefficients, self._raw_roots[:needed], self.base.raw)

    def export(self, value):
        """Export after canceled norms and source decisions were evaluated.

        Calcium retains the selected roots as expressions. QQbar uses its
        exact selected-root arithmetic. Neither route changes a tower value.
        """
        value = self(value)
        if s._CA is None:
            return s.Real._from_raw(self.raw(value), checked=True)
        needed = len(value.coefficients).bit_length()-1
        while len(self._exported_roots) < needed:
            index = len(self._exported_roots)
            radicand = self._evaluate(self.radicands[index], self._exported_roots, self.base.export)
            self._exported_roots.append(s.sqrt_nonnegative(radicand,
                identity='selected quadratic tower already proved the radicand positive'))
        return self._evaluate(value.coefficients, self._exported_roots[:needed], self.base.export)

    @property
    def evidence(self):
        return dict(method='selected_positive_quadratic_tower',
                    base_field_degree=self.base.degree, positive_root_count=len(self.radicands),
                    base_field_construction=self.base.evidence,
                    formal_nonzero_never_used_as_nonzero=True,
                    sign_zero_and_division_by_finite_recursive_selected_identities=True,
                    roots_previously_in_predecessor_field_supported=True,
                    primitive_field_membership_or_factorization_used=False,
                    primitive_join_avoidance_scope='selected_quadratic_extensions_only; base field may use a verified primitive construction',
                    approximate_values_used=False)


class TowerElement:
    __slots__ = ('tower', 'coefficients', 'square_hint')
    def __init__(self, tower, coefficients, *, square_hint=None):
        self.tower, self.coefficients, self.square_hint = tower, tuple(coefficients), square_hint
    def sign(self):
        return self.tower.sign(self)
    def is_zero(self):
        return self.sign() == 0
    def __neg__(self):
        return self.tower._element(self.tower._neg(self.coefficients))
    def __add__(self, other):
        other = self.tower(other)
        return self.tower._element(self.tower._add(self.coefficients, other.coefficients))
    __radd__ = __add__
    def __sub__(self, other):
        return self+-self.tower(other)
    def __rsub__(self, other):
        return self.tower(other)+-self
    def __mul__(self, other):
        other = self.tower(other)
        return self.tower._element(self.tower._mul(self.coefficients, other.coefficients),
                                   square_hint=self if other is self else None)
    __rmul__ = __mul__
    def __truediv__(self, other):
        other = self.tower(other)
        return self.tower._element(self.tower._mul(self.coefficients,
                                                   self.tower._inverse(other.coefficients)))
    def __rtruediv__(self, other):
        return self.tower(other)/self
    def __pow__(self, exponent):
        if not isinstance(exponent, int):
            raise TypeError('An exact tower power requires an integer')
        if exponent < 0:
            return (1/self)**(-exponent)
        if exponent == 2:
            return self*self
        result, power = self.tower(1), self
        while exponent:
            if exponent & 1:
                result = result*power
            power = power*power
            exponent >>= 1
        return result
    def __abs__(self):
        return self if self.sign() >= 0 else -self
    def __eq__(self, other):
        try:
            return (self-self.tower(other)).is_zero()
        except (TypeError, ValueError):
            return False
    def __lt__(self, other):
        return (self-self.tower(other)).sign() < 0
    def __le__(self, other):
        return (self-self.tower(other)).sign() <= 0
    def __gt__(self, other):
        return (self-self.tower(other)).sign() > 0
    def __ge__(self, other):
        return (self-self.tower(other)).sign() >= 0
    def __bool__(self):
        return not self.is_zero()
