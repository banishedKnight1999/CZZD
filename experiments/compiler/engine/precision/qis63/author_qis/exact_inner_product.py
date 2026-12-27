"""The original RIGHT pair/local product in its retained selected tower.

This module evaluates R_pq(zd) [R_p(conj(zu)) tensor R_q(conj(zv))].
The raw source axes and the selected principal circles already belong to the
same source construction. Keeping them together here changes their exact
representation, not the matrix, branch, or scalar phase. The central-Q source
branch remains the responsibility of the caller's original literal helper.
"""
from .exact_scalar import Complex, backend_info
from .exact_matrix import Matrix
from .exact_sector_tail import _circle_root
from .exact_tower_subcontext import restrict_tower


def _add(a, b):
    return a[0]+b[0], a[1]+b[1]


def _multiply(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def _scale(a, value):
    return a[0]*value, a[1]*value


def _axis(vector, zero):
    a, b, c = vector
    return [[(c, zero), (a, -b)], [(a, b), (-c, zero)]]


def _tensor(left, right):
    return [[_multiply(left[i//len(right)][j//len(right[0])],
                       right[i % len(right)][j % len(right[0])])
             for j in range(len(left[0])*len(right[0]))]
            for i in range(len(left)*len(right))]


def _matrix_multiply(left, right, zero):
    result = []
    for row in left:
        values = []
        for j in range(len(right[0])):
            value = (zero, zero)
            for k, factor in enumerate(row):
                value = _add(value, _multiply(factor, right[k][j]))
            values.append(value)
        result.append(values)
    return result


def _rotation(axis, circle, zero):
    c, s = circle
    return [[_add((c*int(i == j), zero), _multiply((zero, s), axis[i][j]))
             for j in range(len(axis))] for i in range(len(axis))]


def _coefficient_matrix(p, q, za, zb, zc, zero):
    """Four commuting Pauli coefficients, with their original complex signs."""
    ca, sa = za; cb, sb = zb; cc, sc = zc
    coefficients = [(cc*ca*cb, -sc*sa*sb),
                    (-sc*ca*sb, cc*sa*cb),
                    (-sc*sa*cb, cc*ca*sb),
                    (-cc*sa*sb, sc*ca*cb)]
    a, b = _axis(p, zero), _axis(q, zero)
    result = []
    for i in range(4):
        row = []
        for j in range(4):
            av, bv = a[i//2][j//2], b[i % 2][j % 2]
            value = _scale(coefficients[0], int(i == j))
            if i % 2 == j % 2:
                value = _add(value, _multiply(coefficients[1], av))
            if i//2 == j//2:
                value = _add(value, _multiply(coefficients[2], bv))
            value = _add(value, _multiply(coefficients[3], _multiply(av, bv)))
            row.append(value)
        result.append(row)
    return result


def _literal_matrix(p, q, za, zb, zc, zero):
    """Independent literal pair rotation times the two local rotations."""
    a, b = _axis(p, zero), _axis(q, zero)
    pair = _rotation(_tensor(a, b), zc, zero)
    local = _tensor(_rotation(a, za, zero), _rotation(b, zb, zero))
    return _matrix_multiply(pair, local, zero)


def source_inner_minus(state, *, with_evidence=False, export_outputs=True,
                       verify_identities=True, progress=None,
                       extra_native_coordinates=None):
    """Return the same source inner-minus matrix from its raw native state.

    With ``export_outputs=False``, return a 4-by-4 list of complex coordinate
    pairs in the operation-local tower retained in the output packet. Otherwise
    export an exact ``Matrix`` through one shared root cache.
    ``with_evidence=True`` returns ``(result, proof)``. The parent tower is never
    extended by roots used only in this matrix evaluation.
    A zero raw Q vector is explicitly rejected; the caller retains the source
    central branch. Optional debug checks compare all sixteen entries with
    the literal matrix product in the same selected tower.
    """
    source_tower = state['tower']; data = state['source_native_axes']
    inputs = dict(P=data['raw_P'], Q=data['raw_Q'], pn=data['P_norm'],
                  qn=data['Q_norm'], c=data['pair_cosine'],
                  tau=data['pair_sine_over_raw_q_norm'], zu=state['zu'],
                  zu_squared=state.get('zu_squared'))
    if extra_native_coordinates is not None:
        inputs['extra_native_coordinates']=extra_native_coordinates
    tower, inputs, restriction = restrict_tower(source_tower, inputs, progress=progress)
    P, Q = inputs['P'], inputs['Q']
    if len(P) != 3 or len(Q) != 4:
        raise ValueError('The retained source axes have incompatible dimensions')
    pn, qn = inputs['pn'], inputs['qn']
    zero, one = tower(0), tower(1)
    def event(name, **values):
        if progress is not None:
            progress('source_inner_minus_'+name, values)
    event('axes_started')
    B = sum((x*x for x in Q[1:]), zero)
    if B.is_zero() or pn.sign() <= 0 or qn.sign() <= 0:
        raise ValueError('The source-native inner product requires noncentral Q and positive norms')
    bn = tower.sqrt(B, name='source_inner_Q_vector_positive_norm')
    p, q = [x/pn for x in P], [x/bn for x in Q[1:]]
    if sum((x*x for x in p), zero) != one or sum((x*x for x in q), zero) != one:
        raise ArithmeticError('A retained source axis lost its exact unit norm')
    zv2 = (Q[0]/qn, -bn/qn)
    zd2 = (inputs['c'], inputs['tau']*bn)
    if any(z[0]*z[0]+z[1]*z[1] != one for z in (zv2, zd2, inputs['zu'])):
        raise ArithmeticError('A retained source circle is not exactly unit')
    event('axes_completed')
    zv, zv_branch = _circle_root(tower, zv2, 'source_inner_zv_principal_half_root')
    zd, zd_branch = _circle_root(tower, zd2, 'source_inner_zd_principal_half_root')
    za, zb = (inputs['zu'][0], -inputs['zu'][1]), (zv[0], -zv[1])
    for circle, square in ((zv, zv2), (zd, zd2)):
        if (circle[0]*circle[0]-circle[1]*circle[1] != square[0]
                or 2*circle[0]*circle[1] != square[1]):
            raise ArithmeticError('A selected principal root changed its defining square')
    event('principal_circles_completed')
    entries = _coefficient_matrix(p, q, za, zb, zd, zero)
    event('native_matrix_completed')
    if verify_identities:
        event('literal_identity_started')
        if entries != _literal_matrix(p, q, za, zb, zd, zero):
            raise ArithmeticError('Native inner-minus coefficients differ from the literal source product')
        event('literal_identity_completed')
    packet = dict(tower=tower, p=p, q=q, zu=tuple(inputs['zu']),
                  zu_squared=inputs['zu_squared'], zv=zv, zv_squared=zv2,
                  zd=zd, zd_squared=zd2, matrix=entries)
    if 'extra_native_coordinates' in inputs:
        packet['extra_native_coordinates']=inputs['extra_native_coordinates']
    if ('aux_zV', 0) in tower.base.values:
        packet['auxiliary'] = {
            'D': [[(tower(tower.base.values['aux_D', i, j, 0]),
                    tower(tower.base.values['aux_D', i, j, 1]))
                   for j in range(4)] for i in range(4)],
            'zV': (tower(tower.base.values['aux_zV', 0]),
                   tower(tower.base.values['aux_zV', 1])),
        }
    proof = dict(
        method='literal_source_inner_minus_in_retained_selected_tower',
        source_order='R_pq(zd) times (R_p(conj(zu)) tensor R_q(conj(zv)))',
        source_noncentral_branch_checked=True,
        source_axis_and_unit_circle_identities_checked=True,
        source_zv_square='(Q0-i*sqrt(sum(Qv**2)))/Q_norm',
        source_zd_square='pair_cosine+i*pair_sine_over_raw_q_norm*sqrt(sum(Qv**2))',
        source_zv_principal_branch=zv_branch,
        source_zd_principal_branch=zd_branch,
        principal_root_square_identities_checked=True,
        all_16_literal_rotation_product_entries_checked=bool(verify_identities),
        expanded_exported_angle_reimport_used=False,
        per_entry_minimal_polynomial_flattening_requested=False,
        configured_export_strategy=('selected_QQbar_values' if
            backend_info()['arithmetic_engine']=='qqbar' else
            'shared_Calcium_selected_root_expressions_with_exact_fallback'),
        complete_matrix_exported=False,
        approximate_values_or_changed_source_branches_used=False,
        operation_local_tower_restriction=restriction,
        tower=tower.evidence)
    state['inner_minus_native_packet'] = packet
    state['inner_minus_native_evidence'] = proof
    result = export_inner_minus(state, progress=progress) if export_outputs else entries
    return (result, proof) if with_evidence else result


def export_inner_minus(state, *, progress=None):
    """Export every entry through the same selected roots, caching only completion."""
    packet = state['inner_minus_native_packet']
    if '_exported_matrix' in packet:
        return packet['_exported_matrix']
    tower = packet['tower']; rows = []
    for i, row in enumerate(packet['matrix']):
        exported_row = []
        for j, value in enumerate(row):
            if progress is not None:
                progress('source_inner_minus_export_entry_started', {'row': i, 'column': j})
            exported_row.append(Complex(tower.export(value[0]), tower.export(value[1])))
            if progress is not None:
                progress('source_inner_minus_export_entry_completed', {'row': i, 'column': j})
        rows.append(exported_row)
    result = Matrix(rows)
    packet['_exported_matrix'] = result
    state['inner_minus_native_evidence']['complete_matrix_exported'] = True
    return result
