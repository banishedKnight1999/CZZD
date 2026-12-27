"""Literal signed SO(4) lift using retained exact real coordinates.

The fixed source Frobenius map replaces B O B-dagger and the sixteen dense
Pauli trace products by their identical four-term real linear combinations.
The helper performs no explicit common-field or primitive construction;
underlying total scalar predicates retain their existing exact machinery.
All source row choices, positive roots and signs are unchanged.
"""
from __future__ import annotations

from author_qis.exact_scalar import Real, sqrt_nonnegative,defer_real
from author_qis.exact_dag_scalar import RealDAGContext
from author_qis.exact_matrix import as_matrix
from author_qis.exact_interval import certified_real_sign
from author_qis.exact_local_lift import _source_coefficient_map


def source_local_lift_retained(orthogonal, *, source_lift_identity,
                               verify_identity=False, progress=None,
                               with_evidence=False,defer_coordinates=True):
    """Return exactly the ordered factors of the original source local lift.

    The named SO(4) constructor identity is a premise when debug verification
    is disabled. The exact first-largest row uses strict positive comparisons;
    equal rows keep their original earliest index. Directed balls can prove a
    sign, and an inconclusive ball uses the existing total exact predicate.
    """
    if not isinstance(source_lift_identity,str) or not source_lift_identity.strip():
        raise ValueError('A named exact source SO(4) constructor identity is required')
    if type(verify_identity) is not bool:
        raise TypeError('The identity-check flag must be boolean')
    if type(defer_coordinates) is not bool:
        raise TypeError('The exact expression-retention flag must be boolean')
    orthogonal=as_matrix(orthogonal)
    if orthogonal.shape!=(4,4):
        raise ValueError('The original source orthogonal factor must have order four')
    def event(name,**details):
        if progress is not None:progress('retained_source_local_lift_'+name,details)
    if verify_identity:
        from author_qis.exact_algebra import frob_squared,eye
        if frob_squared(orthogonal.T*orthogonal-eye(4))!=0 or orthogonal.det()!=1:
            raise ValueError('The supplied source factor is not real special orthogonal')
    event('exact_coordinate_retention_started',deferred=defer_coordinates)
    context=RealDAGContext() if defer_coordinates else None
    coordinates=[[(defer_real(orthogonal[i,j],context=context) if defer_coordinates
                   else Real(orthogonal[i,j])) for j in range(4)] for i in range(4)]
    event('exact_coordinate_retention_completed',deferred=defer_coordinates)

    coefficients=[]
    for i,row in enumerate(_source_coefficient_map()):
        event('coefficient_row_started',row=i)
        coefficients.append([sum((coordinates[r][c]*weight for r,c,weight in terms),Real(0))
                             for terms in row])
        event('coefficient_row_completed',row=i)
    lengths=[]
    for i,row in enumerate(coefficients):
        event('row_norm_squared_started',row=i)
        lengths.append(sum((value*value for value in row),Real(0)))
        event('row_norm_squared_completed',row=i)
    pivot=0;comparisons=[]
    for i in range(1,4):
        event('first_largest_comparison_started',candidate=i,incumbent=pivot)
        sign,proof=certified_real_sign(lengths[i]-lengths[pivot],with_evidence=True)
        comparisons.append(dict(candidate=i,incumbent=pivot,comparison=proof))
        if sign>0:pivot=i
        event('first_largest_comparison_completed',candidate=i,selected_row=pivot,sign=sign)
    positive,positive_proof=certified_real_sign(lengths[pivot],with_evidence=True)
    if positive<=0:
        raise ArithmeticError('The source coefficient matrix has no positive row norm')
    event('source_row_selected',pivot=pivot)

    first_numerators=[]
    for i in range(4):
        event('first_numerator_started',coordinate=i)
        first_numerators.append(sum((coefficients[i][j]*coefficients[pivot][j]
                                     for j in range(4)),Real(0)))
        event('first_numerator_completed',coordinate=i)
    second_numerators=coefficients[pivot]
    event('positive_row_norm_started',pivot=pivot)
    norm=sqrt_nonnegative(lengths[pivot],identity='positive source first-longest coefficient row norm squared')
    event('positive_row_norm_completed',pivot=pivot)
    # Evaluate each sum before dividing by this one shared selected positive
    # norm. This is coefficient*b from the literal source, by distributivity.
    first_values=[];second_values=[]
    for name,numerators,output in (('first',first_numerators,first_values),
                                   ('second',second_numerators,second_values)):
        for i,value in enumerate(numerators):
            event('factor_coordinate_started',factor=name,coordinate=i)
            output.append(value/norm)
            event('factor_coordinate_completed',factor=name,coordinate=i)
    from author_qis.exact_algebra import quat_matrix,local_lift,_magic_basis_transform,frob_squared,kron
    first,second=quat_matrix(first_values),quat_matrix(second_values)
    event('source_factors_completed',pivot=pivot)
    if verify_identity:
        original=_magic_basis_transform(orthogonal,inverse=True)
        literal_first,literal_second=local_lift(original,verify_identities=True)
        if (frob_squared(first-literal_first)!=0 or frob_squared(second-literal_second)!=0
                or frob_squared(kron(first,second)-original)!=0):
            raise ArithmeticError('Retained coefficient evaluation changed a signed source factor')
    proof={
        'method':'literal_signed_source_lift_by_fixed_real_frobenius_coefficients',
        'source_lift_identity':source_lift_identity,
        'source_special_orthogonal_constructor_premise_supplied':True,
        'source_special_orthogonal_identity_checked':verify_identity,
        'literal_signed_factor_identity_checked':verify_identity,
        'coefficient_formula':'C_ij = sum_rs (B†(E_i tensor E_j)B)_rs O_rs / 4',
        'fixed_signed_permutation_coefficient_map_reused':True,
        'exact_expression_DAG_coordinates_retained':defer_coordinates,
        'deferred_exact_predicate_policy':('directed enclosure proofs with complete exact QQbar fallback' if defer_coordinates else None),
        'dense_magic_and_pauli_trace_products_used_in_primary_evaluation':False,
        'joint_real_field_or_primitive_construction_used':False,
        'field_construction_scope':'No explicit field join in this helper; total backend predicates retain their existing exact machinery',
        'first_largest_row_rule_preserved':True,'selected_row':pivot,
        'row_comparison_proofs':comparisons,'positive_row_norm_proof':positive_proof,
        'source_positive_row_norm_preserved':True,
        'first_numerators_summed_before_shared_normalization':True,
        'both_source_factor_signs_preserved':True,
        'approximate_values_or_tolerance_decisions_used':False,
    }
    return ((first,second),proof) if with_evidence else (first,second)
