"""The original KAK left columns evaluated before exporting a scaled action.

The source raw eigencolumns and linked spectral roots are inputs, never
reselected here.  A verified base extension places those raw columns in the
same selected tower as Apos. Calcium evaluates the original linked-real
column formula with one positive denominator per column. The canonical
QQbar/reference route uses the equivalent reduced squared magnitude and
exact selected sign. Both retain every original scalar and linked phase.
"""
from . import exact_scalar as scalar
from .exact_scalar import (Real, Complex, canonicalize, sqrt_nonnegative,
                           real_from_identity)
from .exact_matrix import Matrix, as_matrix, eye
from .exact_outer_product import PairMatrices
from .exact_tower_extension import extend_tower_base,extend_tower_with_field
from .exact_interval import (
    certified_real_sign, certified_nonzero_real_product_sign,
)


def native_positive_left_columns(packet, raw_vectors, spectral_roots, *,
        unit_phase=1, original_unit_action=None, verify_identity=False,
        progress=None, probe_bits=64, join_scope='column',native_column_data=None,
        coordinate_export='auto'):
    """Return the unchanged source O_L and an exact evaluation witness.

    ``packet`` is the source positive action in the computational basis and
    contains its native entries, tower, scale square and named factorization
    proof.  In the magic basis, ``phase*Apos = s*Uc`` for s>0.  The raw real
    columns have exactly the signs and ordering already chosen by the source
    kernel procedure. No normalized action matrix is flattened here.

    ``coordinate_export`` is an exact evaluation policy. ``auto`` and
    ``retained`` use the original formula in Calcium and canonical values in
    QQbar. ``canonical`` and ``retained_squared`` retain the equivalent
    squared-magnitude reference evaluation; QQbar exports are necessarily
    canonical. All policies preserve the source values and linked signs.
    The direct original formula introduces no coordinate zero/sign branch.
    When the caller retains both original positive normalization objects and
    their source identities, their product is reused instead of constructing
    the identical mixed square root for that column.
    """
    raw=as_matrix(raw_vectors);roots=tuple(Complex(x) for x in spectral_roots)
    phase=Complex(unit_phase)
    if raw.shape!=(4,4) or len(roots)!=4:
        raise ValueError('Source KAK raw columns and roots must have order four')
    if int(probe_bits)<2:raise ValueError('At least two directed-ball bits are required')
    if join_scope not in ('column','all'):
        raise ValueError('Exact column evaluation scope must be column or all')
    if native_column_data is not None and len(native_column_data)!=4:
        raise ValueError('Retained source-kernel provenance must have four ordered columns')
    if coordinate_export not in ('auto','canonical','retained','retained_squared'):
        raise ValueError('Exact coordinate export must be auto, canonical, retained, or retained_squared')
    canonical_outputs=(coordinate_export=='canonical' or scalar._CA is None)
    direct_source_formula=(not canonical_outputs and coordinate_export!='retained_squared')
    premise=packet.get('proof',{}).get('source_factorization_identity')
    if not isinstance(premise,str) or not premise.strip():
        raise ValueError('A named exact positive-source factorization is required')
    def event(name,**details):
        if progress is not None:progress('native_squared_columns_'+name,details)
    source_tower=packet['tower'];arithmetic=PairMatrices(source_tower)
    magic_entries=arithmetic.magic(packet['entries'])
    native_packet={'entries':magic_entries,'scale_square':packet['scale_square']}
    if packet['scale_square'].sign()<=0:
        raise ArithmeticError('The source positive scale square is not positive')
    if 'positive_scale_specs' in packet:
        squares=[spec['square'] for spec in packet['positive_scale_specs']]
        if not squares or any(square.sign()<=0 for square in squares):
            raise ArithmeticError('An original source scale square is not strictly positive')
        if verify_identity:
            product=source_tower(1)
            for square in squares:product=product*square
            if product!=packet['scale_square']:
                raise ArithmeticError('The original source scale squares changed their product')
        if not direct_source_formula:
            inverse_key=tuple(square.coefficients for square in squares)
            if packet.get('native_scale_factor_inverse_key')!=inverse_key:
                inverses=[]
                for factor_index,square in enumerate(squares):
                    event('original_base_scale_inverse_started',factor_index=factor_index)
                    inverses.append(source_tower(1)/square)
                    event('original_base_scale_inverse_completed',factor_index=factor_index)
                packet['native_scale_factor_inverses']=inverses
                packet['native_scale_factor_inverse_key']=inverse_key
            native_packet['scale_factor_inverses']=packet['native_scale_factor_inverses']
    elif not direct_source_formula:
        inverse_key=packet['scale_square'].coefficients
        if packet.get('native_scale_inverse_key')!=inverse_key:
            event('original_base_scale_inverse_started',factor_index=None)
            packet['native_scale_inverse']=source_tower(1)/packet['scale_square']
            packet['native_scale_inverse_key']=inverse_key
            event('original_base_scale_inverse_completed',factor_index=None)
        native_packet['scale_inverse']=packet['native_scale_inverse']
    external={}
    for i in range(4):
        for j in range(4):
            if certified_real_sign(raw[i,j].imag)!=0:
                raise ValueError('The original spectral raw columns must be real')
            external[i,j]=raw[i,j].real
    extensions=[];global_context=None
    def join(selected,column=None):
        event('verified_base_join_started',external_coordinate_count=len(selected),column=column)
        retained=(None if native_column_data is None or column is None
                  else native_column_data[column])
        if retained is None:
            joined=extend_tower_base(source_tower,native_packet,selected,progress=progress)
        else:
            context=retained['native_context'];pairs=retained['native_numerator']
            if len(pairs)!=4 or any(not imaginary.is_zero() for _,imaginary in pairs):
                raise ValueError('Retained source raw numerators must have four real native coordinates')
            if verify_identity and any(context.scalar(pair)!=raw[i,column]
                                       for i,pair in enumerate(pairs)):
                raise ArithmeticError('Retained native numerator differs from the final signed source raw column')
            joined=extend_tower_with_field(source_tower,native_packet,context,
                {(i,column):pair[0] for i,pair in enumerate(pairs)},progress=progress,
                use_tensor=True)
        extensions.append(joined[3])
        event('verified_base_join_completed',degree=joined[0].base.degree,column=column)
        return joined
    if join_scope=='all':global_context=join(external)
    columns=[];norms=[];coordinate_evidence=[];normalization_evidence=[];debug_action=None
    for j,root in enumerate(roots):
        t,mapped,coordinates,extension=(global_context if global_context is not None
            else join({(i,j):external[i,j] for i in range(4)},column=j))
        entries=mapped['entries'];scale_square=mapped['scale_square']
        scale_inverses=mapped.get('scale_factor_inverses')
        math=PairMatrices(t);zero=t(0)
        vector=[coordinates[i,j] for i in range(4)]
        norm=sum((x*x for x in vector),zero)
        if norm.sign()<=0:raise ArithmeticError('An original raw eigencolumn vanished')
        if verify_identity:
            norms.append(t.export(norm))
            if debug_action is None:
                debug_action=(Matrix([[Complex(t.export(a),t.export(b)) for a,b in row]
                                      for row in entries]),t.export(scale_square))
        norm_inverse=None if direct_source_formula else t(1)/norm
        denominator=None
        if direct_source_formula:
            event('literal_positive_denominator_started',column=j)
            source_record=(None if native_column_data is None else native_column_data[j])
            original_scale=packet.get('original_positive_scale')
            scale_identity=packet.get('original_positive_scale_identity')
            original_norm=(None if source_record is None else
                           source_record.get('original_positive_norm'))
            norm_identity=(None if source_record is None else
                           source_record.get('original_positive_norm_identity'))
            reuse=(isinstance(original_scale,Real) and isinstance(original_norm,Real)
                and isinstance(scale_identity,str) and bool(scale_identity.strip())
                and isinstance(norm_identity,str) and bool(norm_identity.strip()))
            if reuse:
                if verify_identity:
                    if (certified_real_sign(original_scale)<=0 or
                            certified_real_sign(original_norm)<=0):
                        raise ArithmeticError('An original source normalization is not strictly positive')
                    if (original_scale*original_scale!=t.export(scale_square) or
                            original_norm*original_norm!=t.export(norm)):
                        raise ArithmeticError('An original source normalization has the wrong defining square')
                denominator=original_scale*original_norm
            else:
                denominator=sqrt_nonnegative(t.export(scale_square*norm),
                    identity='The original source positive scale square and the nonzero raw-column squared norm are strictly positive; their positive root is s*||r_j||')
            normalization_evidence.append(dict(column=j,
                original_positive_scale_and_kernel_norm_reused=reuse,
                original_scale_constructor_identity=scale_identity if reuse else None,
                original_kernel_norm_constructor_identity=norm_identity if reuse else None,
                positive_normalization_identity='sqrt(kappa^2*nu_j^2)=kappa*nu_j for the original strictly positive source normalizations' if reuse else None,
                both_original_positive_objects_reused=reuse,
                positivity_and_defining_squares_dense_checked=bool(reuse and verify_identity),
                mixed_positive_root_constructed=not reuse))
            event('literal_positive_denominator_completed',column=j)
        column=[]
        for i in range(4):
            value=math.zero
            for k in range(4):
                value=math.add(value,math.mul(entries[i][k],(vector[k],zero)))
            event('action_raw_coordinate_completed',column=j,coordinate=i)
            if direct_source_formula:
                event('literal_linked_coordinate_export_started',column=j,coordinate=i)
                retained=Complex(t.export(value[0]),t.export(value[1]))
                event('literal_linked_coordinate_export_completed',column=j,coordinate=i)
                linked=phase*retained*root.conjugate()
                if verify_identity and linked.imag!=0:
                    raise ArithmeticError('The original linked source coordinate is not exactly real')
                output=real_from_identity(linked,
                    identity='The original signed KAK identity phase*Apos*r_j=s*||r_j||*w_j*OL_j has real OL_j, unit original linked w_j, and positive s and ||r_j||. Thus phase*Apos*r_j*conj(w_j) is exactly real.')/denominator
                if verify_identity:
                    squared=(retained.real*retained.real+retained.imag*retained.imag)/(denominator*denominator)
                    if output*output!=squared:
                        raise ArithmeticError('The literal linked source coordinate changed its squared magnitude')
                column.append(output)
                coordinate_evidence.append(dict(column=j,coordinate=i,
                    reduced_squared_magnitude_zero=None,
                    zero_decision='not_required_by_literal_original_source_formula',
                    directed_sign=None,
                    selected_real_identity_premise_supplied=True,
                    linked_real_identity_checked=bool(verify_identity),
                    positive_denominator_reused_from_column=True,
                    final_signed_coordinate_canonicalized=False,
                    exported_square_identity_checked=bool(verify_identity)))
                event('source_coordinate_completed',column=j,coordinate=i)
                continue
            numerator=value[0]*value[0]+value[1]*value[1]
            event('squared_numerator_completed',column=j,coordinate=i)
            # Scale inverses were evaluated once in the original smaller
            # source base, before adjoining a raw eigencolumn. The raw norm
            # inverse is likewise shared by this column's four coordinates.
            magnitude=numerator*norm_inverse
            event('raw_norm_removed',column=j,coordinate=i)
            if scale_inverses is None:
                magnitude=magnitude*mapped['scale_inverse']
            else:
                for factor_index,inverse in enumerate(scale_inverses):
                    magnitude=magnitude*inverse
                    event('positive_scale_square_removed',column=j,coordinate=i,
                          factor_index=factor_index)
            event('reduced_squared_magnitude_started',column=j,coordinate=i,
                  formal_coefficient_count=len(magnitude.coefficients),
                  nonzero_coefficient_count=sum(not x.is_zero() for x in magnitude.coefficients),
                  base_field_degree=t.base.degree)
            # A formal coefficient vector can represent zero in a reducible
            # selected tower. Its finite recursive predicate makes the exact
            # decision before either backend exports the value.
            direction=magnitude.sign()
            if direction<0:raise ArithmeticError('An exact source squared coordinate is negative')
            event('reduced_squared_magnitude_completed',column=j,coordinate=i,
                  is_zero=direction==0)
            if direction==0:
                output=Real(0);sign_evidence=None
            else:
                event('selected_magnitude_export_started',column=j,coordinate=i,
                      canonical=canonical_outputs)
                squared=(Real._from_raw(t.raw(magnitude),checked=True)
                         if canonical_outputs else t.export(magnitude))
                event('selected_magnitude_export_completed',column=j,coordinate=i,
                      canonical=canonical_outputs)
                # Export only retained components for directed enclosures.
                # No canonical action coordinate or exact product with w is
                # needed. Positive scale and raw norm preserve the sign.
                retained=Complex(t.export(value[0]),t.export(value[1]))
                sign,sign_evidence=certified_nonzero_real_product_sign(
                    (phase,retained,root.conjugate()),
                    nonzero_real_identity='The original linked source column identity phase*Apos*r_j=s*||r_j||*w_j*OL_j makes this amplitude real. Its exact reduced squared magnitude is positive, and both s and ||r_j|| are positive.',
                    probe_bits=probe_bits,with_evidence=True,
                    verify_identity=verify_identity)
                output=sign*sqrt_nonnegative(squared,
                    identity='The finite exact selected-tower predicate proved this reduced source squared magnitude positive')
                if canonical_outputs:
                    output=canonicalize(output).real
                if verify_identity and output*output!=squared:
                    raise ArithmeticError('The exact signed source coordinate changed its squared magnitude')
            column.append(output)
            coordinate_evidence.append(dict(column=j,coordinate=i,
                reduced_squared_magnitude_zero=direction==0,
                zero_decision='finite_recursive_exact_selected_tower_predicate',
                directed_sign=sign_evidence,
                final_signed_coordinate_canonicalized=canonical_outputs,
                exported_square_identity_checked=bool(verify_identity and direction!=0)))
            event('source_coordinate_completed',column=j,coordinate=i)
        columns.append(column)
    result=Matrix([[columns[j][i] for j in range(4)] for i in range(4)])
    if verify_identity:
        if original_unit_action is None:
            raise ValueError('Dense debug verification requires the original unit magic action')
        unit_action=as_matrix(original_unit_action)
        if unit_action.shape!=(4,4):raise ValueError('The unit magic action must have order four')
        if phase.real*phase.real+phase.imag*phase.imag!=1:
            raise ArithmeticError('The supplied source scalar phase is not unit')
        action,scale_square=debug_action
        scale=sqrt_nonnegative(scale_square,identity='source positive scale square')
        if phase*action!=scale*unit_action:
            raise ArithmeticError('The retained source action factorization is false')
        if result.T*result!=eye(4):
            raise ArithmeticError('The unchanged source real left factor is not orthogonal')
        for j in range(4):
            norm=sqrt_nonnegative(norms[j],identity='nonzero original raw-column squared norm')
            for i in range(4):
                literal=sum((unit_action[i,k]*raw[k,j] for k in range(4)),Complex(0))/norm
                if literal!=roots[j]*result[i,j]:
                    raise ArithmeticError('The original normalized linked spectral identity changed')
    reused_normalizations=sum(row['original_positive_scale_and_kernel_norm_reused']
                               for row in normalization_evidence)
    proof=dict(method=('native_positive_action_literal_original_linked_real_column'
        if direct_source_formula else 'native_positive_action_raw_column_reduced_squared_magnitude'),
        source_factorization_identity=premise,
        source_factorization_premise_supplied=True,
        source_positive_scale_square_checked=True,
        original_raw_basis_and_linked_roots_unchanged=True,
        raw_column_norms_checked_nonzero=True,
        retained_source_kernel_column_count=(0 if native_column_data is None else
                                             sum(item is not None for item in native_column_data)),
        retained_kernel_signs_and_column_order_dense_checked=bool(
            verify_identity and native_column_data is not None and join_scope=='column'),
        positive_scale_and_raw_column_norm_canceled_before_coordinate_export=not direct_source_formula,
        positive_scale_and_raw_column_norm_canceled_before_canonical_export=canonical_outputs,
        selected_base_extensions=extensions,
        exact_base_join_scope=join_scope,
        all_raw_columns_joined_into_one_primitive=join_scope=='all',
        scale_square_division=('original_shared_positive_scale_times_original_kernel_norm'
            if direct_source_formula and reused_normalizations==4 else
            'positive_source_denominator_with_partial_original_object_reuse'
            if direct_source_formula and reused_normalizations else
            'single_positive_source_denominator' if direct_source_formula else
            'successive_original_positive_scale_squares' if 'positive_scale_specs' in packet else 'single_product'),
        source_scale_inverses_precomputed_before_raw_base_extension=not direct_source_formula,
        raw_column_norm_inverse_reused_for_four_coordinates=not direct_source_formula,
        positive_original_source_denominator_reused_for_four_coordinates=direct_source_formula,
        original_positive_normalization_objects_reused_count=reused_normalizations,
        same_original_positive_scale_reused_across_all_four_columns=reused_normalizations==4,
        original_positive_normalization_metadata_policy='Use the original exact scale and kernel norm only when both source constructor identities are retained; otherwise construct the same mixed positive root',
        original_positive_normalization_evidence=normalization_evidence,
        original_linked_real_identity_premise_supplied=direct_source_formula,
        original_linked_real_identity_checked=bool(direct_source_formula and verify_identity),
        coordinate_zero_or_sign_branch_used=not direct_source_formula,
        squared_numerator_expanded=bool(not direct_source_formula or verify_identity),
        squared_numerator_expanded_during_construction=not direct_source_formula,
        exported_square_identity_checked_in_debug=bool(verify_identity),
        action_coordinate_canonical_export_used=False,
        spectral_half_root_exact_product_constructed=direct_source_formula,
        requested_coordinate_export=coordinate_export,
        effective_coordinate_export=('canonical_selected_algebraic_values'
            if canonical_outputs else 'retained_Calcium_literal_original_source_formula'
            if direct_source_formula else 'retained_Calcium_squared_magnitude_reference'),
        exact_zero_sign_decision=('not_required_by_literal_original_source_formula' if direct_source_formula
            else 'finite_recursive_selected_tower_predicate'),
        final_signed_coordinates_canonicalized=canonical_outputs,
        selected_positive_square_roots_preserved=True,
        source_dense_factorization_and_spectral_identities_checked=bool(verify_identity),
        coordinate_evidence=coordinate_evidence,
        approximate_decisions_used=False)
    return result,proof
