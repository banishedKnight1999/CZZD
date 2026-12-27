"""Exact positive source action with a retained common normalization.

The source core is C=D0 Ed Z0.H D.H V.  This module evaluates the same
Apos=s*C, where s is the product of the original strictly positive factors,
without adjoining their half-root magnitudes before native matrix products.
The scale square remains in the selected tower.  No source phase or branch
is selected here beyond the same exact principal and central conventions.
"""
from .exact_outer_product import PairMatrices
from .exact_tower_subcontext import restrict_tower


def source_positive_action(state,*,with_evidence=False,progress=None,verify_identities=True):
    t=state['tower'];auxiliary=state.get('auxiliary')
    if auxiliary is None:
        v=t.base.values
        auxiliary={'D':[[tuple(t(v['aux_D',i,j,k]) for k in range(2))
                          for j in range(4)] for i in range(4)],
                   'zV':tuple(t(v['aux_zV',k]) for k in range(2))}
    inputs={key:state[key] for key in ('source_native_axes','zu_squared','conjugator_native_quaternion')}
    inputs['auxiliary']=auxiliary
    t,local,restriction=restrict_tower(t,inputs,progress=progress)
    arithmetic=PairMatrices(t);data=local['source_native_axes'];zero,one=t(0),t(1)
    def event(name,**details):
        if progress:progress(name,details)
    P,Q=data['raw_P'],data['raw_Q'];m=data['m'];qconj=local['conjugator_native_quaternion']
    B=sum((x*x for x in Q[1:]),zero)
    if B.is_zero():raise ValueError('Native positive action requires the source noncentral Q branch')
    bn=t.sqrt(B,name='positive_action_Q_vector_norm')
    p=[x/data['P_norm'] for x in P];q=[x/bn for x in Q[1:]]
    zu2=local['zu_squared'];zv2=(Q[0]/data['Q_norm'],-bn/data['Q_norm'])
    zd2=(data['pair_cosine'],data['pair_sine_over_raw_q_norm']*bn)
    zV=local['auxiliary']['zV'];zV2=arithmetic.mul(zV,zV)
    if verify_identities:
        if any(sum((x*x for x in v),zero)!=one for v in (p,q,m,qconj)):
            raise ArithmeticError('A positive-action source axis or quaternion is not unit')
        if any(c*c+s*s!=one for c,s in (zu2,zv2,zd2,zV)):
            raise ArithmeticError('A positive-action source circle is not unit')
    i2,i4=arithmetic.eye(2),arithmetic.eye(4)
    aa,bb,mm=map(arithmetic.axis,(p,q,m))
    specs=[];branches=[]
    def principal_numerator(involution,square,pole_imaginary_sign,name):
        c,s=square
        if c==-one:
            branches.append(name+'_selected_imaginary_pole')
            specs.append(('constant',one))
            return arithmetic.scale(involution,(zero,t(pole_imaginary_sign)))
        branches.append(name+'_positive_real_principal_or_inverse_principal')
        specs.append(('positive_root',2*(one+c)))
        return arithmetic.sum(arithmetic.scale(i4,(one+c,zero)),
                              arithmetic.scale(involution,(zero,s)))
    if qconj[0]==-one:
        gamma=arithmetic.scale(arithmetic.kron(arithmetic.axis([zero,zero,one]),mm),arithmetic.i)
        specs.append(('constant',one));branches.append('gamma_negative_central_positive_iZ')
    else:
        gamma=arithmetic.sum(arithmetic.scale(i4,(one+qconj[0],zero)),
            arithmetic.scale(arithmetic.kron(arithmetic.axis(qconj[1:]),mm),arithmetic.i))
        specs.append(('positive_root',2*(one+qconj[0])));branches.append('gamma_positive_half_root')
    ed=principal_numerator(arithmetic.kron(aa,bb),zd2,1,'ed')
    u=principal_numerator(arithmetic.kron(aa,i2),(zu2[0],-zu2[1]),-1,'inverse_u')
    v=principal_numerator(arithmetic.kron(i2,bb),(zv2[0],-zv2[1]),-1,'inverse_v')
    zz=arithmetic.kron(arithmetic.axis([zero,zero,one]),arithmetic.axis([zero,zero,one]))
    if zV2[0]==-one:
        pair_v=arithmetic.scale(zz,(zero,zV[1]));specs.append(('constant',one))
        branches.append('V_actual_imaginary_pole')
    else:
        direction=zV[0].sign()
        if direction==0:raise ArithmeticError('A nonpole source V has zero real part')
        pair_v=arithmetic.scale(arithmetic.sum(arithmetic.scale(i4,(one+zV2[0],zero)),
            arithmetic.scale(zz,(zero,zV2[1]))),(t(direction),zero))
        specs.append(('constant',2*direction*zV[0]));branches.append('V_actual_real_sign')
    action=gamma
    event('positive_action_native_numerators_ready')
    for name,factor in (('ed',ed),('inverse_u',u),('inverse_v',v),
                        ('D_adjoint',arithmetic.dagger(local['auxiliary']['D'])),('V',pair_v)):
        action=arithmetic.product(action,factor)
        event('positive_action_native_factor_multiplied',factor=name)
    # Multiply only the source scale squares.  Individual positive roots are
    # left implicit until a caller explicitly requests them.  This exactly
    # equals the square of their positive product, including every pole.
    scale_square=one
    scale_specs=[]
    for index,(kind,value) in enumerate(specs):
        if value.sign()<=0:
            raise ArithmeticError('A selected source scale is not strictly positive')
        square=value if kind=='positive_root' else value*value
        scale_square=scale_square*square
        scale_specs.append({'kind':kind,'value':value,'square':square})
    proof={'method':'identical_positive_source_action_in_local_selected_tower',
        'source_order':'gamma Ed inverse_u inverse_v D_adjoint V',
        'source_branches':branches,'individual_scale_positivity_checked':True,
        'positive_scale_square_equals_product_of_source_scale_squares':True,
        'source_factorization_identity':'Apos is the product of the exact positive-scaled source factors, hence Apos=s*C with s>0 and s^2=scale_square.',
        'half_root_magnitudes_removed_from_action':True,
        'source_unit_input_identities_checked':bool(verify_identities),
        'operation_local_root_dependencies':restriction,'approximate_decisions_used':False,
        'source_positive_scale_product_not_evaluated':True,
        'individual_positive_scale_roots_deferred':True,'tower':t.evidence}
    packet={'tower':t,'entries':action,'scale_square':scale_square,
            'positive_scale_specs':scale_specs,'source_inputs':local,'proof':proof}
    state['positive_action_native_packet']=packet
    event('positive_action_native_completed',scale_count=len(scale_specs))
    return (packet,proof) if with_evidence else packet


def positive_action_scales(packet):
    """Materialize the original individual positive scales only on demand."""
    if 'positive_scales' not in packet:
        t=packet['tower'];scales=[]
        for index,spec in enumerate(packet['positive_scale_specs']):
            value=spec['value']
            scales.append(t.sqrt(value,name='source_positive_action_scale_'+str(index))
                          if spec['kind']=='positive_root' else value)
        packet['positive_scales']=tuple(scales)
    return packet['positive_scales']


def export_positive_action(packet,*,canonical=False,progress=None):
    """Export only when requested; the native O_L path need not export Apos."""
    from .exact_outer_product import _export_matrix
    key='canonical_matrix' if canonical else 'retained_matrix'
    if key not in packet:
        packet[key]=_export_matrix(packet['tower'],packet['entries'],
                                  canonical=canonical,progress=progress)
    return packet[key]
