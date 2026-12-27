"""The prescribed signed SO(4) lift evaluated in one selected field.

For a real magic-basis matrix O and quaternion basis matrices E_i, the literal
source coefficient is tr((E_i tensor E_j)^dagger B O B^dagger)/4. Cyclicity of
trace evaluates it as the real Frobenius product of O with the fixed signed
permutation B^dagger(E_i tensor E_j)B, divided by four. The first-longest-row
rule and its positive row norm are unchanged.
"""
from .exact_scalar import Real
from .exact_matrix import as_matrix
from .exact_joint import JointRealField
from .exact_numberfield import _q
from .exact_quadratic_tower import SelectedQuadraticTower

_COEFFICIENT_MAP=None


def _source_coefficient_map():
    global _COEFFICIENT_MAP
    if _COEFFICIENT_MAP is None:
        from .exact_algebra import I,I2,X,Y,Z,kron,_magic_basis_transform
        basis=(I2,I*X,I*Y,I*Z)
        result=[]
        for first in basis:
            row=[]
            for second in basis:
                orthogonal=_magic_basis_transform(kron(first,second))
                row.append(tuple((i,j,Real(orthogonal[i,j]).as_fraction()/4)
                    for i in range(4) for j in range(4) if orthogonal[i,j]!=0))
            result.append(tuple(row))
        _COEFFICIENT_MAP=tuple(result)
    return _COEFFICIENT_MAP


def source_local_lift_orthogonal(orthogonal,*,source_lift_identity,
                                 verify_identity=False,progress=None,
                                 with_evidence=False):
    """Return the identical ordered pair from the source signed local lift.

    The supplied matrix is the unchanged real special-orthogonal KAK factor.
    The named constructor identity is a premise in production. Debug mode
    compares both quaternion matrices with the original literal source lift,
    including its sign choice, and verifies the resulting tensor matrix.
    """
    if not isinstance(source_lift_identity,str) or not source_lift_identity.strip():
        raise ValueError('A named source special-orthogonal factor identity is required')
    orthogonal=as_matrix(orthogonal)
    if orthogonal.shape!=(4,4):raise ValueError('The source SO(4) factor must have order four')
    if verify_identity:
        from .exact_algebra import frob_squared,eye
        if frob_squared(orthogonal.T*orthogonal-eye(4))!=0 or orthogonal.det()!=1:
            raise ValueError('The supplied source factor is not real special orthogonal')
    def event(event_name,**data):
        if progress is not None:progress('source_local_lift_'+event_name,data)
    coordinates={(i,j):Real(orthogonal[i,j]) for i in range(4) for j in range(4)}
    field=JointRealField(coordinates,progress=progress)
    zero=field.domain(0)
    coeff=[[sum((field.domain(_q(c))*field.values[r,s] for r,s,c in terms),zero)
            for terms in row] for row in _source_coefficient_map()]
    lengths=[sum((x*x for x in row),zero) for row in coeff]
    pivot=0
    for i in range(1,4):
        if field.sign(lengths[i]-lengths[pivot])>0:pivot=i
    if field.sign(lengths[pivot])<=0:
        raise ValueError('The source coefficient matrix has no positive row norm')
    # Both literal source quaternions have the same positive denominator.
    # Their numerators are evaluated in the base before that one radical is
    # adjoined, so related coefficient fields cannot expand between columns.
    first_numerators=[sum((coeff[i][j]*coeff[pivot][j] for j in range(4)),zero)
                      for i in range(4)]
    second_numerators=coeff[pivot]
    tower=SelectedQuadraticTower(field,progress=progress)
    norm=tower.sqrt(tower(lengths[pivot]),name='source_first_longest_row_positive_norm')
    first_values=[tower.export(tower(value)/norm) for value in first_numerators]
    second_values=[tower.export(tower(value)/norm) for value in second_numerators]
    from .exact_algebra import quat_matrix,local_lift,_magic_basis_transform,frob_squared,kron
    first,second=quat_matrix(first_values),quat_matrix(second_values)
    event('native_source_factors_completed',pivot=pivot,base_degree=field.degree)
    if verify_identity:
        original=_magic_basis_transform(orthogonal,inverse=True)
        literal_first,literal_second=local_lift(original,verify_identities=True)
        if (frob_squared(first-literal_first)!=0 or frob_squared(second-literal_second)!=0
                or frob_squared(kron(first,second)-original)!=0):
            raise ArithmeticError('The shared-field lift changed a source signed factor')
    proof={
        'method':'same_source_quaternion_coefficient_lift_in_one_selected_field',
        'source_lift_identity':source_lift_identity,
        'source_special_orthogonal_premise_supplied':True,
        'literal_signed_factor_identity_checked':bool(verify_identity),
        'cyclic_trace_coefficient_identity_used':True,
        'first_largest_row_rule_preserved':True,'selected_row':pivot,
        'source_positive_row_norm_preserved':True,
        'both_source_factor_signs_preserved':True,
        'common_field':field.evidence,'tower':tower.evidence,
        'approximate_values_used':False,
    }
    return ((first,second),proof) if with_evidence else (first,second)
