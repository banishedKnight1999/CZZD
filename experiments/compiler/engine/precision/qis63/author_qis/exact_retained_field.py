"""Compress retained coordinates inside their known selected ambient field.

The finite probes here affect representation only. They use exact rational
linear algebra on native powers of an already known coordinate. If no one
coordinate generates all the requested values, the unchanged ambient context
is returned. No source branch, eigenspace, selected root or sign is chosen.
"""
from fractions import Fraction

from . import exact_scalar as scalar
from .exact_numberfield import _q, _fraction
from .exact_joint import JointRealField


def _native_coordinates(context, values):
    from .exact_kernel import JointFieldMatrix
    if not isinstance(context, (JointRealField, JointFieldMatrix)):
        raise TypeError('A retained selected real field context is required')
    if not isinstance(values, dict):
        raise TypeError('Named native field coordinates must be a dictionary')
    native = {}
    coefficients = {}
    for name, value in values.items():
        if isinstance(value, (int, Fraction)) and not isinstance(value, bool):
            value = context.domain(_q(Fraction(value)))
        elif (not isinstance(value, scalar._backend.gr_elem)
              or value.parent() is not context.domain):
            raise ValueError('A retained coordinate belongs to a different native coefficient field')
        native[name] = value
        coefficients[name] = (context.field.coefficients(value)
                              if context.field is not None else (_fraction(value),))
    return native, coefficients


def _power_basis(context, generator):
    """Exact echelon basis with each row's polynomial in the same generator."""
    n = context.field.degree
    rows = []
    power = context.domain(1)
    for degree in range(n + 1):
        vector = list(context.field.coefficients(power))
        vector += [Fraction(0)] * (n - len(vector))
        polynomial = [Fraction(0)] * (n + 1)
        polynomial[degree] = Fraction(1)
        for pivot, row, representation in rows:
            factor = vector[pivot]
            if not factor:
                continue
            vector = [a - factor * b for a, b in zip(vector, row)]
            polynomial = [a - factor * b for a, b in zip(polynomial, representation)]
        if not any(vector):
            return degree, rows
        pivot = next(i for i, value in enumerate(vector) if value)
        divisor = vector[pivot]
        rows.append((pivot, [v / divisor for v in vector],
                     [v / divisor for v in polynomial]))
        rows.sort(key=lambda row: row[0])
        power = power * generator
    raise ArithmeticError('Native powers exceeded their exact ambient field dimension')


def _represent(coefficients, rows, dimension, degree):
    vector = list(coefficients) + [Fraction(0)] * (dimension - len(coefficients))
    polynomial = [Fraction(0)] * degree
    for pivot, row, representation in rows:
        factor = vector[pivot]
        if not factor:
            continue
        vector = [a - factor * b for a, b in zip(vector, row)]
        polynomial = [a + factor * b for a, b in zip(polynomial, representation)]
    return None if any(vector) else tuple(polynomial)


def _evaluate(domain, generator, polynomial):
    value = domain(0)
    for coefficient in reversed(polynomial):
        value = value * generator + domain(_q(coefficient))
    return value


def compress_retained_coordinates(context, values, *, progress=None):
    """Return a verified smaller native context when a coordinate generates it.

    Each input already has a rational-polynomial representation in the known
    ambient primitive. The at-most-one-probe-per-nonconstant-coordinate menu is
    finite and ordered. Failure to find a smaller coordinate-generated field
    is inconclusive and preserves the original context and all exact values.
    """
    native, coefficients = _native_coordinates(context, values)
    ambient_degree = context.field.degree if context.field is not None else 1
    proof = dict(method='finite_native_coordinate_generator_subfield_compression',
                 ambient_field_degree=ambient_degree,
                 native_coordinate_count=len(native),
                 retained_native_coordinate_domains_checked=True,
                 coordinate_order_preserved=True,
                 subfield_membership_decisions_use_exact_rational_linear_algebra=True,
                 coordinate_membership_rediscovery_used=False,
                 source_choices_changed=False, approximate_values_used=False,
                 probes=[], compressed=False,
                 complete_original_ambient_field_fallback_retained=True)

    def event(name, **details):
        if progress is not None:
            progress('retained_coordinate_subfield_' + name, details)

    if all(len(poly) <= 1 for poly in coefficients.values()):
        proof.update(selected_coordinate_field_degree=1,
                     outcome='all_requested_coordinates_rational')
        return context, native, proof

    for index, (name, generator) in enumerate(native.items()):
        if len(coefficients[name]) <= 1:
            continue
        event('power_basis_started', coordinate_index=index, ambient_degree=ambient_degree)
        degree, basis = _power_basis(context, generator)
        probe = dict(coordinate_index=index, generated_field_degree=degree)
        proof['probes'].append(probe)
        event('power_basis_completed', **probe)
        if degree == ambient_degree:
            probe['outcome'] = 'one_coordinate_already_generates_full_ambient_field'
            proof.update(selected_coordinate_field_degree=ambient_degree,
                         outcome='full_ambient_field_required_by_one_coordinate')
            return context, native, proof
        representations = {}
        for key, polynomial in coefficients.items():
            representation = _represent(polynomial, basis, ambient_degree, degree)
            if representation is None:
                break
            representations[key] = representation
        if len(representations) != len(native):
            probe['outcome'] = 'coordinate_subfield_does_not_contain_all_values'
            continue
        # These are equalities of native field elements, before any selected
        # scalar export. They certify the complete polynomial transport map.
        if any(_evaluate(context.domain, generator, representations[key]) != value
               for key, value in native.items()):
            raise ArithmeticError('Exact retained-coordinate polynomial reconstruction failed')
        event('selected_generator_export_started', coordinate_index=index, degree=degree)
        raw_generator = context.field.selected_raw(generator)
        reduced = JointRealField.from_raw({'retained_generator': raw_generator}, progress=progress)
        if reduced.degree != degree:
            raise ArithmeticError('The selected generator degree disagrees with its native power span')
        # The constructor may use another primitive in its quadratic shortcut.
        # Evaluate at its verified representation of g, not at K.gen().
        selected_generator = reduced.values['retained_generator']
        transported = {key: _evaluate(reduced.domain, selected_generator, polynomial)
                       for key, polynomial in representations.items()}
        probe['outcome'] = 'all_native_coordinate_polynomial_identities_verified'
        proof.update(compressed=True, selected_coordinate_field_degree=degree,
                     selected_generator_coordinate_index=index,
                     selected_generator_export_count=1,
                     all_native_polynomial_identities_verified=True,
                     selected_generator_degree_verified=True,
                     outcome='strict_selected_subfield_constructed')
        event('completed', **proof)
        return reduced, transported, proof

    proof.update(selected_coordinate_field_degree=None,
                 outcome='no_tested_coordinate_generates_all_values_ambient_context_retained')
    event('ambient_fallback', **proof)
    return context, native, proof
