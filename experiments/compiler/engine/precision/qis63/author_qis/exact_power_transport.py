"""Exact reuse of a verified selected primitive's powers.

This module changes only evaluation of rational coefficient polynomials.  It
does not select or join fields, isolate roots, or decide membership.  The
caller supplies the already constructed native target field and embedded old
primitive.  The optional independent embedding check verifies that premise
once, before any coefficient is transported.
"""
from __future__ import annotations

from fractions import Fraction

from . import exact_scalar as scalar
from .exact_numberfield import SelectedNumberField, _q


class SelectedPowerTransport:
    """Evaluate old reduced coefficient tuples by a cached native power basis.

    ``verify_embedding=False`` is only for a caller that already holds the
    selected equality ``target(embedded_primitive) == source.theta``.  The
    evidence distinguishes that inherited premise from an equality executed
    here.  Domain checks are always performed before the low-level native
    coefficient reader is called.
    """

    def __init__(self, source, target, embedded_primitive, *,
                 verify_embedding=True, selected_embedding_premise=None):
        if not isinstance(source, SelectedNumberField) or not isinstance(target, SelectedNumberField):
            raise TypeError('Source and target must be existing selected native number fields')
        if type(verify_embedding) is not bool:
            raise TypeError('The independent embedding-check flag must be boolean')
        if (not isinstance(embedded_primitive, scalar._backend.gr_elem)
                or embedded_primitive.parent() is not target.K):
            raise ValueError('The embedded old primitive belongs to a different target domain')
        if not verify_embedding and not isinstance(selected_embedding_premise, str):
            raise ValueError('An inherited selected embedding needs a named exact premise')
        if not verify_embedding and not selected_embedding_premise.strip():
            raise ValueError('The selected embedding premise cannot be empty')
        self.source = source
        self.target = target
        self.embedded_primitive = embedded_primitive
        if verify_embedding and target.selected_raw(embedded_primitive) != source.theta:
            raise ArithmeticError('The embedded primitive has a different selected value')
        powers = [target.K(1)]
        for _ in range(1, source.degree):
            powers.append(powers[-1] * embedded_primitive)
        self.powers = tuple(powers)
        self.evidence = {
            'method': 'cached_native_powers_of_existing_verified_selected_primitive',
            'source_degree': source.degree,
            'target_degree': target.degree,
            'precomputed_power_count': len(powers),
            'selected_embedding_checked_here': verify_embedding,
            'selected_embedding_inherited_premise': selected_embedding_premise if not verify_embedding else None,
            'new_field_or_primitive_search_performed': False,
            'root_or_membership_decisions_changed': False,
            'coefficient_evaluation_is_exact_rational_linear_combination': True,
        }

    def _coefficients(self, coefficients):
        result = []
        for value in coefficients:
            if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
                raise TypeError('A coefficient tuple must contain exact Python integers or Fractions')
            result.append(Fraction(value))
        while result and not result[-1]:
            result.pop()
        if len(result) > self.source.degree:
            raise ValueError('The source coefficient polynomial must already be reduced')
        return tuple(result)

    def evaluate_coefficients(self, coefficients):
        """Exact linear combination; no intermediate multiplication by theta."""
        coefficients = self._coefficients(coefficients)
        answer = self.target.K(0)
        for coefficient, power in zip(coefficients, self.powers):
            if coefficient:
                answer = answer + power * self.target.K(_q(coefficient))
        return answer

    def evaluate_native(self, coefficient):
        """Transport one native old coefficient after checking domain identity."""
        if (not isinstance(coefficient, scalar._backend.gr_elem)
                or coefficient.parent() is not self.source.K):
            raise ValueError('The old coefficient belongs to a different native source domain')
        return self.evaluate_coefficients(self.source.coefficients(coefficient))

    def horner_reference(self, coefficients):
        """Literal current fallback evaluation for exact pairing and timing."""
        coefficients = self._coefficients(coefficients)
        answer = self.target.K(0)
        for coefficient in reversed(coefficients):
            answer = answer * self.embedded_primitive + self.target.K(_q(coefficient))
        return answer
