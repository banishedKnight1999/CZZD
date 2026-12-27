"""Literal real KAK columns for an exact unit action and coordinate kernels.

This evaluates the same source columns by their defining spectral identity.
It does not choose a new basis, normalization, or linked root.
"""
from .exact_scalar import Real,canonicalize
from .exact_matrix import as_matrix,Matrix,eye
from .exact_interval import certified_real_sign


def coordinate_unit_left_columns(action,raw_vectors,spectral_roots,*,
                                  unit_action_identity,verify_identity=False,
                                  progress=None):
    """Return identical columns, or None when raw kernels are not coordinates.

    The caller supplies the source premise that ``action`` is Uc, a unitary
    matrix, and action*raw_j=w_j*OL_j with OL_j real. Here raw_j is proved
    explicitly to be a signed standard coordinate vector. For a nonzero
    component of w_j, OL_j=component(action*raw_j)/component(w_j). This
    cancels the common spectral component directly, including its linked sign.
    No exact field containing every unrelated column is needed.
    """
    if not isinstance(unit_action_identity,str) or not unit_action_identity.strip():
        raise ValueError('A named exact unit-action identity is required')
    action,raw_vectors=as_matrix(action),as_matrix(raw_vectors)
    roots=tuple(spectral_roots)
    if action.shape!=(4,4) or raw_vectors.shape!=(4,4) or len(roots)!=4:
        raise ValueError('Coordinate KAK recovery requires order-four inputs')
    indices=[];orientations=[]
    for j in range(4):
        found=[]
        for i in range(4):
            value=raw_vectors[i,j]
            if certified_real_sign(value.imag)!=0:return None
            if certified_real_sign(value.real)!=0:found.append((i,value.real))
        if len(found)!=1:return None
        i,value=found[0]
        if certified_real_sign(value-1)==0:orientation=1
        elif certified_real_sign(value+1)==0:orientation=-1
        else:return None
        indices.append(i);orientations.append(orientation)
    if len(set(indices))!=4:return None
    columns=[];charts=[]
    for j,(index,orientation,root) in enumerate(zip(indices,orientations,roots)):
        if certified_real_sign(root.real)!=0:component='real';denominator=root.real
        elif certified_real_sign(root.imag)!=0:component='imag';denominator=root.imag
        else:raise ValueError('A source spectral root cannot be zero')
        column=[]
        for i in range(4):
            part=action[i,index].real if component=='real' else action[i,index].imag
            value=orientation*part/denominator
            # Canonicalize the final divided value, after the exact common
            # spectral component has canceled, instead of joining raw columns.
            column.append(canonicalize(value).real)
            if progress is not None:
                progress('coordinate_unit_column_value_completed',{'column':j,'coordinate':i})
        columns.append(column)
        charts.append({'source_coordinate':index,'source_orientation':orientation,
                       'component':component})
    result=Matrix([[columns[j][i] for j in range(4)] for i in range(4)])
    if verify_identity:
        if result.T*result!=eye(4):
            raise ArithmeticError('Coordinate source columns are not orthonormal')
        for j in range(4):
            for i in range(4):
                if result[i,j]*roots[j]!=orientations[j]*action[i,indices[j]]:
                    raise ArithmeticError('Coordinate source spectral identity failed')
    evidence={
        'method':'literal_unit_action_coordinate_spectral_component_division',
        'unit_action_identity':unit_action_identity,'unit_action_premise_supplied':True,
        'signed_standard_raw_columns_checked':True,'source_coordinate_charts':charts,
        'source_linked_root_signs_preserved':True,
        'column_orthonormality_and_literal_identity_checked':bool(verify_identity),
        'global_action_column_field_join_used':False,'approximate_decisions_used':False,
    }
    return result,evidence
