"""The same RIGHT outer core evaluated before related roots are exported.

The literal order is D0 Ed Z0.H D.H V. The selected gamma quaternion, inner
pair/local product, original D and V stay in one dependency-closed tower.
Only the completed matrix is exported, through the shared selected-root cache.
"""
from .exact_scalar import Complex, backend_info, sqrt_nonnegative
from .exact_matrix import Matrix
from .exact_inner_product import source_inner_minus
from .exact_outer_product import PairMatrices


def prepare_outer_core_from_positive_action(state, packet=None, *,
        with_evidence=False, verify_identities=True, progress=None):
    """Retain the exact source core as ``Apos / sqrt(scale_square)``.

    The positive-action constructor keeps the five original source scales
    strictly positive, including their central and imaginary-pole cases.
    Their product is therefore the selected positive square root of the
    product of their squares. No half-root factor enters a native matrix
    product here. The same source inputs and native action packet remain
    available to later column evaluation; no fake unitary is substituted.

    This returns a native *factorization packet*, not normalized coordinate
    entries. ``export_outer_core(state)`` materializes the complete exact
    matrix using one shared positive divisor after action reduction.
    """
    if packet is None:
        from .exact_positive_action import source_positive_action
        packet=source_positive_action(state,verify_identities=verify_identities,
                                      progress=progress)
    t=packet['tower'];entries=packet['entries'];square=packet['scale_square']
    if len(entries)!=4 or any(len(row)!=4 for row in entries):
        raise ValueError('The positive source action must have order four')
    if square.tower is not t or any(coordinate.tower is not t
            for row in entries for pair in row for coordinate in pair):
        raise ValueError('The source action and its scale must share one selected tower')
    specs=packet['positive_scale_specs']
    if len(specs)!=5:
        raise ValueError('The source core requires its five original positive scale factors')
    # Independently validate the scalar factor witness without normalizing
    # individual matrix factors or joining their half-root fields.
    product=t(1)
    for spec in specs:
        value=spec['value']
        if value.tower is not t or value.sign()<=0:
            raise ValueError('Every source scale specification must be strictly positive')
        if spec['kind']=='positive_root':factor_square=value
        elif spec['kind']=='constant':factor_square=value*value
        else:raise ValueError('Unknown positive source scale specification')
        if factor_square!=spec['square']:
            raise ArithmeticError('A source scale specification has a wrong defining square')
        product=product*factor_square
    if product!=square:
        raise ArithmeticError('The retained scale square differs from the source product')
    proof=dict(method='same_source_core_as_retained_positive_action_over_one_positive_root',
        source_matrix_order='D0 Ed Z0.H D.H V',
        source_factorization_identity=packet['proof']['source_factorization_identity'],
        source_factorization_status='positive_action_constructor_identity',
        five_original_positive_scale_specifications_checked=True,
        product_of_source_scale_squares_checked=True,
        positive_product_equals_selected_positive_sqrt=True,
        all_16_literal_factor_product_entries_checked=False,
        parent_tower_mutated=False,
        individual_half_root_matrix_products_formed=False,
        per_entry_minimal_polynomial_flattening_requested=False,
        configured_export_strategy=('selected_QQbar_values' if
            backend_info()['arithmetic_engine']=='qqbar' else
            'shared_Calcium_selected_root_expressions_with_exact_fallback'),
        complete_matrix_exported=False,approximate_values_used=False,
        positive_action=packet['proof'],tower=t.evidence)
    native=dict(tower=t,numerator_entries=entries,positive_divisor_square=square,
        action_packet=packet,source_inputs=packet['source_inputs'],proof=proof,
        representation='native_numerator_over_single_selected_positive_root')
    state['positive_action_native_packet']=packet
    state['outer_core_native_packet']=native
    if progress is not None:
        progress('source_outer_core_positive_action_factorization_ready',
                 {'positive_scale_count':5,'native_positive_root_count':len(t.radicands)})
    return (native,proof) if with_evidence else native


def source_outer_core(state, *, with_evidence=False, export_outputs=True,
                      verify_identities=True, progress=None):
    """Return the unchanged source outer core, or its native complex entries.

    The caller has already completed the source quaternion tail. The central
    raw-Q branch remains in its existing literal recovery. No parent root or
    emitted phase is changed, and no per-entry canonical flattening is requested.
    """
    source_tower=state['tower']
    if 'quaternion_tail_native' not in state:
        raise ValueError('The source outer core requires the retained quaternion tail')
    auxiliary=state.get('auxiliary')
    if auxiliary is None:
        values=source_tower.base.values
        auxiliary={
            'D':[[tuple(source_tower(values['aux_D',i,j,k]) for k in range(2))
                   for j in range(4)] for i in range(4)],
            'zV':tuple(source_tower(values['aux_zV',k]) for k in range(2))}
    extra=dict(qgamma=state['quaternion_tail_native']['qgamma'],
               m=state['source_native_axes']['m'],D=auxiliary['D'],zV=auxiliary['zV'])
    if 'conjugator_native_quaternion' in state:
        extra['qconj']=state['conjugator_native_quaternion']
    inner,inner_proof=source_inner_minus(state,with_evidence=True,export_outputs=False,
        verify_identities=verify_identities,progress=progress,
        extra_native_coordinates=extra)
    packet=state['inner_minus_native_packet'];t=packet['tower']
    mapped=packet['extra_native_coordinates'];qg=mapped['qgamma'];m=mapped['m']
    D,zV=mapped['D'],mapped['zV'];math=PairMatrices(t);zero,one=t(0),t(1)
    def event(name,**details):
        if progress is not None:progress('source_outer_core_'+name,details)
    if len(qg)!=4 or len(m)!=3 or len(D)!=4 or any(len(row)!=4 for row in D):
        raise ValueError('The source outer-core inputs have incompatible dimensions')
    if verify_identities:
        if (sum((x*x for x in qg),zero)!=one or sum((x*x for x in m),zero)!=one
                or zV[0]*zV[0]+zV[1]*zV[1]!=one):
            raise ArithmeticError('A source outer-core quaternion, axis or circle lost its unit norm')
        if math.product(math.dagger(D),D)!=math.eye(4):
            raise ArithmeticError('The original source D is not unitary')
    gamma=math.sum(math.scale(math.eye(4),(qg[0],zero)),
        math.scale(math.kron(math.axis(qg[1:]),math.axis(m)),math.i))
    event('gamma_matrix_completed')
    entries=math.product(gamma,inner)
    event('gamma_times_inner_completed')
    entries=math.product(entries,math.dagger(D))
    event('original_D_dagger_completed')
    # The final source ZZ rotation is diagonal. Right multiplication therefore
    # multiplies its four original columns by zV,conj(zV),conj(zV),zV.
    diagonal=[zV,math.conj(zV),math.conj(zV),zV]
    entries=[[math.mul(value,diagonal[j]) for j,value in enumerate(row)] for row in entries]
    event('original_V_completed')
    if verify_identities:
        zz=math.kron(math.axis([zero,zero,one]),math.axis([zero,zero,one]))
        V=math.sum(math.scale(math.eye(4),(zV[0],zero)),math.scale(zz,(zero,zV[1])))
        literal=math.product(gamma,math.product(inner,math.product(math.dagger(D),V)))
        if entries!=literal:
            raise ArithmeticError('The retained outer core differs from the literal source factor order')
        event('literal_matrix_identity_completed')
    proof=dict(method='source_outer_core_in_one_dependency_closed_selected_tower',
        source_matrix_order='D0 Ed Z0.H D.H V',
        original_gamma_quaternion_and_m_axis_preserved=True,
        original_D_dagger_and_V_phase_preserved=True,
        source_input_unit_identities_checked=bool(verify_identities),
        all_16_literal_factor_product_entries_checked=bool(verify_identities),
        final_ZZ_diagonal_column_multiplication_identity_used=True,
        parent_tower_mutated=False,
        per_entry_minimal_polynomial_flattening_requested=False,
        configured_export_strategy=('selected_QQbar_values' if
            backend_info()['arithmetic_engine']=='qqbar' else
            'shared_Calcium_selected_root_expressions_with_exact_fallback'),
        complete_matrix_exported=False, approximate_values_used=False,
        inner_product=inner_proof,tower=t.evidence)
    state['outer_core_native_packet']=dict(tower=t,entries=entries,proof=proof,
        inner_packet=packet,gamma=gamma,extra_native_coordinates=mapped)
    result=export_outer_core(state,progress=progress) if export_outputs else entries
    return (result,proof) if with_evidence else result


def export_outer_core(state, *, progress=None):
    """Export only the completed source core through its shared local roots."""
    packet=state['outer_core_native_packet']
    if 'matrix' in packet:return packet['matrix']
    t=packet['tower'];rows=[]
    scaled='numerator_entries' in packet
    if scaled:
        if 'positive_divisor' not in packet:
            if progress is not None:
                progress('source_outer_core_shared_positive_divisor_started',{})
            packet['positive_divisor']=sqrt_nonnegative(t.export(packet['positive_divisor_square']),
                identity='product of the five verified strictly positive source scale factors')
            if progress is not None:
                progress('source_outer_core_shared_positive_divisor_completed',{})
        divisor=packet['positive_divisor']
    for i,row in enumerate(packet['numerator_entries'] if scaled else packet['entries']):
        values=[]
        for j,pair in enumerate(row):
            if progress is not None:
                progress('source_outer_core_export_entry_started',{'row':i,'column':j})
            real,imaginary=t.export(pair[0]),t.export(pair[1])
            if scaled:real,imaginary=real/divisor,imaginary/divisor
            values.append(Complex(real,imaginary))
            if progress is not None:
                progress('source_outer_core_export_entry_completed',{'row':i,'column':j})
        rows.append(values)
    result=Matrix(rows);packet['matrix']=result
    packet['proof']['complete_matrix_exported']=True
    return result
