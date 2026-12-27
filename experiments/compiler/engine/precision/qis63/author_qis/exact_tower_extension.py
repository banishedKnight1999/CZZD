"""Extend a selected tower's base without changing its selected radicals.

The original real primitive and the external selected real numbers are joined
by the existing verified finite common-field construction. Every old base
coefficient is then evaluated as its exact rational polynomial in the embedded
old primitive. The positive radical definitions and their order are retained;
no independence assumption is made when a root enters the larger base field.
"""
from fractions import Fraction
from weakref import WeakKeyDictionary

from . import exact_scalar as scalar
from .exact_joint import JointRealField
from .exact_numberfield import _q,_fraction
from .exact_quadratic_tower import SelectedQuadraticTower, TowerElement

_CANONICAL_ROOT_SHADOWS=WeakKeyDictionary()


def _canonical_root_shadow(source):
    """Share value-preserving canonical root caches without mutating a parent."""
    cached=_CANONICAL_ROOT_SHADOWS.get(source)
    if (cached is not None and cached.base is source.base
            and cached.radicands==source.radicands and cached.names==source.names):
        return cached
    shadow=SelectedQuadraticTower(source.base)
    shadow.radicands=list(source.radicands)
    shadow.names=list(source.names)
    shadow._raw_roots=list(source._raw_roots)
    inherited=getattr(source,'_canonical_root_source',None)
    if inherited is not None:shadow._canonical_root_source=inherited
    _CANONICAL_ROOT_SHADOWS[source]=shadow
    return shadow


def extend_tower_base(source_tower, native_values, real_values, *, progress=None):
    """Return ``(tower, mapped_packet, external_values, evidence)`` exactly.

    ``native_values`` is a nested packet of source-tower elements and literal
    metadata, as accepted by ``restrict_tower``. ``real_values`` maps arbitrary
    hashable names to external exact real scalars. Its returned values are
    constants in the extended tower, with their verified selected embeddings.
    The source tower, its coefficient field and its export caches are unchanged.
    """
    if not isinstance(source_tower,SelectedQuadraticTower):
        raise TypeError('A selected positive source tower is required')
    if not isinstance(real_values,dict):
        raise TypeError('Named external exact real values must be a dictionary')
    # Validate the complete source packet before any expensive field join.
    def validate(value):
        if isinstance(value,TowerElement):
            if value.tower is not source_tower:
                raise ValueError('A base extension cannot mix unrelated source towers')
        elif isinstance(value,(list,tuple)):
            for item in value:validate(item)
        elif isinstance(value,dict):
            if any(not isinstance(key,str) for key in value):
                raise TypeError('Native selected-tower packet keys must be strings')
            for item in value.values():validate(item)
        elif value is None or isinstance(value,(str,int,bool,Fraction)):
            return
        else:
            raise TypeError('Unsupported value in a selected-tower packet')
    validate(native_values)
    def event(event_name,**details):
        if progress is not None:progress('selected_tower_base_extension_'+event_name,details)
    original_base=source_tower.base
    names=list(real_values)
    requested={}
    for index,name in enumerate(names):
        requested['external',index]=scalar._qq(scalar.Real(real_values[name])._v)
        event('external_value_selected',index=index,name=str(name))
    primitive_key=('original','selected_primitive')
    if original_base.field is not None:
        requested[primitive_key]=original_base.field.theta
    base=JointRealField.from_raw(requested,progress=progress)
    original_primitive=(base.values[primitive_key]
                        if original_base.field is not None else None)
    power_transport=None
    if original_base.field is not None:
        from .exact_power_transport import SelectedPowerTransport
        event('coefficient_powers_started',source_degree=original_base.degree,
              target_degree=base.degree)
        power_transport=SelectedPowerTransport(original_base.field,base.field,
            original_primitive,verify_embedding=False,
            selected_embedding_premise='The completed JointRealField construction independently verified the original selected primitive embedding.')
        event('coefficient_powers_completed',**power_transport.evidence)
    coefficient_cache={}
    def transfer(coefficient):
        if original_base.field is None:
            return base.domain(coefficient)
        if (not isinstance(coefficient,scalar._backend.gr_elem)
                or coefficient.parent() is not original_base.domain):
            raise ValueError('An original tower coefficient belongs to a different native field')
        polynomial=tuple(original_base.field.coefficients(coefficient))
        if polynomial not in coefficient_cache:
            coefficient_cache[polynomial]=power_transport.evaluate_coefficients(polynomial)
        return coefficient_cache[polynomial]
    external_coefficients={name:base.values['external',index]
                           for index,name in enumerate(names)}
    # Preserve names used by source constructors, including their auxiliary
    # matrices. External names are returned separately and cannot overwrite one.
    base.values={name:transfer(value) for name,value in original_base.values.items()}
    local=SelectedQuadraticTower(base,progress=progress)
    def transfer_coefficients(coefficients):
        return tuple(transfer(coefficient) for coefficient in coefficients)
    for index,radicand in enumerate(source_tower.radicands):
        if len(radicand)>1<<index:
            raise ValueError('The source selected radical definitions are not triangular')
        local.radicands.append(transfer_coefficients(radicand))
        local.names.append(source_tower.names[index])
    # Canonical root values do not change when their defining coefficients
    # are transported to a larger field. Evaluate them lazily over a shadow
    # of the smaller original base, shared by per-column extensions. The
    # source's own definitions and caches remain untouched. New roots added
    # subsequently to local still use their local defining equations.
    local._canonical_root_source=_canonical_root_shadow(source_tower)
    def remap(value):
        if isinstance(value,TowerElement):
            # Optional square hints and expression caches are not values. New
            # exports use the new shared base primitive and the same radicals.
            return local._element(transfer_coefficients(value.coefficients))
        if isinstance(value,list):return [remap(item) for item in value]
        if isinstance(value,tuple):return tuple(remap(item) for item in value)
        if isinstance(value,dict):return {key:remap(item) for key,item in value.items()}
        return value
    mapped=remap(native_values)
    external={name:local(value) for name,value in external_coefficients.items()}
    evidence={
        'method':'verified_selected_base_extension_with_original_positive_radicals',
        'original_base_field_degree':original_base.degree,
        'extended_base_field_degree':base.degree,
        'external_selected_real_count':len(names),
        'common_field_construction':base.evidence,
        'old_primitive_selected_embedding_verified':original_base.field is not None,
        'rational_source_base':original_base.field is None,
        'all_base_coefficients_transferred_by_rational_polynomial_evaluation':True,
        'native_coefficient_transport':(power_transport.evidence if power_transport is not None
                                        else {'method':'exact_rational_constant_inclusion'}),
        'positive_root_count':len(local.radicands),
        'original_positive_root_order_and_definitions_preserved':True,
        'root_independence_assumed':False,
        'formal_nonzero_used_as_selected_nonzero':False,
        'source_positive_branches_inherited':True,
        'canonical_root_evaluation':'shared_nonmutating_shadow_of_original_selected_base',
        'original_selected_root_value_reuse_enabled_after_exact_coefficient_transport':True,
        'duplicate_root_positivity_checks_performed':False,
        'parent_tower_mutated':False,'approximate_values_used':False,
    }
    event('completed',**evidence)
    return local,mapped,external,evidence


def extend_tower_with_field(source_tower,native_values,external_context,
                            external_values,*,progress=None,use_tensor=False):
    """Join one retained selected primitive and transport all its coordinates.

    ``external_context`` is an existing JointRealField or JointFieldMatrix.
    Its native real coordinates already have exact rational-polynomial
    representations in that selected primitive. Re-proving every coordinate's
    field membership after a join is unnecessary: the one verified primitive
    embedding transports all of those polynomials. Rational columns do not
    require their ambient kernel field to be adjoined at all.
    """
    from .exact_kernel import JointFieldMatrix
    if not isinstance(external_context,(JointRealField,JointFieldMatrix)):
        raise TypeError('A retained selected real field context is required')
    if not isinstance(external_values,dict):
        raise TypeError('Named native external field coordinates must be a dictionary')
    if type(use_tensor) is not bool:
        raise TypeError('The optional tensor representation flag must be boolean')
    if use_tensor:
        from .exact_tensor_tower import try_tensor_tower_transport
        tensor=try_tensor_tower_transport(source_tower,native_values,
            external_context,external_values,progress=progress)
        if tensor is not None:
            return tensor
    from .exact_retained_field import compress_retained_coordinates
    ambient_degree=(external_context.field.degree
                    if external_context.field is not None else 1)
    external_context,external_values,compression=compress_retained_coordinates(
        external_context,external_values,progress=progress)
    field=external_context.field;domain=external_context.domain
    representations={}
    for name,value in external_values.items():
        if isinstance(value,(int,Fraction)) and not isinstance(value,bool):
            value=domain(_q(Fraction(value)))
        elif not isinstance(value,scalar._backend.gr_elem) or value.parent() is not domain:
            raise ValueError('A retained coordinate belongs to a different native coefficient field')
        representations[name]=(field.coefficients(value) if field is not None
                               else (_fraction(value),))
    needs_primitive=any(len(polynomial)>1 for polynomial in representations.values())
    primitive_name=('retained_external_field','selected_primitive')
    requested=({primitive_name:scalar.Real._from_raw(field.theta,checked=True)}
               if needs_primitive else {})
    local,mapped,joined,base_proof=extend_tower_base(source_tower,native_values,
                                                  requested,progress=progress)
    primitive=(joined[primitive_name].coefficients[0] if needs_primitive else None)
    external_transport=None
    if needs_primitive:
        from .exact_power_transport import SelectedPowerTransport
        external_transport=SelectedPowerTransport(field,local.base.field,primitive,
            verify_embedding=False,
            selected_embedding_premise='The completed selected-base extension independently verified this retained external primitive embedding.')
    transported={}
    for name,polynomial in representations.items():
        if not needs_primitive:
            value=local.base.domain(_q(polynomial[0] if polynomial else Fraction(0)))
        else:
            value=external_transport.evaluate_coefficients(polynomial)
        transported[name]=local(value)
    proof={
        'method':'one_retained_selected_primitive_join_with_polynomial_coordinate_transport',
        'external_ambient_field_degree':ambient_degree,
        'external_field_degree':field.degree if field is not None else 1,
        'external_coordinate_count':len(representations),
        'external_primitive_required':needs_primitive,
        'selected_external_primitive_join_count':int(needs_primitive),
        'retained_native_coordinate_domains_checked':True,
        'all_external_coordinates_transported_by_original_rational_polynomials':True,
        'per_coordinate_membership_rediscovery_used':False,
        'caller_retained_field_representations_used':True,
        'rational_columns_omit_unused_ambient_field':not needs_primitive,
        'retained_coordinate_subfield_compression':compression,
        'external_coefficient_transport':(external_transport.evidence
            if external_transport is not None else {'method':'exact_rational_constant_inclusion'}),
        'selected_base_extension':base_proof,'approximate_values_used':False,
    }
    if progress is not None:progress('selected_tower_retained_field_transport_completed',proof)
    return local,mapped,transported,proof
