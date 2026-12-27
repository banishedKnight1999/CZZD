"""Selected-tower transport through a proved product-degree field.

This bridge changes representation only after the selected tensor-base constructor proves the full product
degree. An inconclusive degree witness leaves the existing primitive-field
transport available unchanged.
"""
from fractions import Fraction

from .exact_joint import JointRealField
from .exact_quadratic_tower import SelectedQuadraticTower, TowerElement
from .exact_retained_field import compress_retained_coordinates, _native_coordinates
from .exact_tower_extension import _canonical_root_shadow
from .exact_numberfield import _q


def _validate_packet(source, value):
    if isinstance(value, TowerElement):
        if value.tower is not source:
            raise ValueError('Tensor transport cannot mix unrelated selected towers')
    elif isinstance(value, (list, tuple)):
        for item in value:
            _validate_packet(source, item)
    elif isinstance(value, dict):
        if any(not isinstance(key, str) for key in value):
            raise TypeError('Native selected-tower packet keys must be strings')
        for item in value.values():
            _validate_packet(source, item)
    elif value is None or isinstance(value, (str, int, bool, Fraction)):
        return
    else:
        raise TypeError('Unsupported value in a selected-tower packet')


def try_tensor_tower_transport(source, packet, external_context, external_values,
                               *, progress=None):
    """Return the same native packet/coordinates in a proved tensor field.

    ``None`` means only that this optional representation did not apply. It
    makes no statement about the existence of a source recovery or its values.
    """
    if not isinstance(source, SelectedQuadraticTower):
        raise TypeError('A selected positive source tower is required')
    _validate_packet(source, packet)
    external_native, _ = _native_coordinates(external_context, external_values)
    if not isinstance(source.base, JointRealField) or source.base.field is None:
        return None
    ambient_degree = external_context.field.degree if external_context.field is not None else 1
    external_context, external_native, compression = compress_retained_coordinates(
        external_context, external_native, progress=progress)
    external_native, representations = _native_coordinates(external_context, external_native)
    if external_context.field is None or not any(len(poly)>1 for poly in representations.values()):
        return None
    from .exact_tensor_base import SelectedTensorBase
    base = SelectedTensorBase.try_create(source.base, external_context.field.theta,
                                        progress=progress)
    if base is None:
        return None
    # The original K is literally the coefficient field of K[T]/P_beta.
    # No old coefficient is expanded in a different primitive element.
    base.values = {key: base.domain(value) for key, value in source.base.values.items()}
    local = SelectedQuadraticTower(base, progress=progress)
    def transfer_coefficients(coefficients):
        return tuple(base.domain(value) for value in coefficients)
    for index, radicand in enumerate(source.radicands):
        if len(radicand)>1<<index:
            raise ValueError('The source selected radical definitions are not triangular')
        local.radicands.append(transfer_coefficients(radicand))
        local.names.append(source.names[index])
    local._canonical_root_source = _canonical_root_shadow(source)
    def remap(value):
        if isinstance(value, TowerElement):
            return local._element(transfer_coefficients(value.coefficients))
        if isinstance(value, list):
            return [remap(item) for item in value]
        if isinstance(value, tuple):
            return tuple(remap(item) for item in value)
        if isinstance(value, dict):
            return {key: remap(item) for key, item in value.items()}
        return value
    coordinates = {}
    for key, polynomial in representations.items():
        value = base.domain(0)
        for rational in reversed(polynomial):
            value = value*base.generator + base.domain(_q(rational))
        coordinates[key] = local(value)
    mapped = remap(packet)
    proof = dict(method='verified_selected_product_degree_tensor_transport',
        original_base_field_degree=source.base.degree,
        extended_base_field_degree=base.degree,
        external_ambient_field_degree=ambient_degree,
        external_field_degree=external_context.field.degree,
        external_coordinate_count=len(coordinates),
        external_primitive_required=True,
        selected_external_primitive_join_count=0,
        selected_external_generator_adjunction_count=1,
        retained_native_coordinate_domains_checked=True,
        all_external_coordinates_transported_by_original_rational_polynomials=True,
        old_native_coefficients_embedded_as_constant_coefficients=True,
        per_coordinate_membership_rediscovery_used=False,
        caller_retained_field_representations_used=True,
        retained_coordinate_subfield_compression=compression,
        selected_tensor_field=base.evidence,
        positive_root_count=len(local.radicands),
        original_positive_root_order_and_definitions_preserved=True,
        selected_radical_independence_assumed=False,
        parent_tower_mutated=False, approximate_values_used=False)
    if progress is not None:
        progress('selected_tower_tensor_transport_completed', proof)
    return local, mapped, coordinates, proof
