"""Exact algebraic implementation of manuscript recovery identities.

Zero branches use exact equality, including degenerate axes and central sectors.
Only the complete circuit is rounded, by exact_ir in manuscript Section 15.
The legacy optional tolerance argument accepts only None or zero; it cannot
introduce a numerical branch threshold.
"""
from .exact_runtime import ar
from .exact_branch_beta import exact_left_beta
from .exact_branch_bounds import preserves_parity, bounds
from .exact_algebra import (I2,X,Y,Z,PAULI,as_matrix,trace,kron,frob,unit,dot,cross,
    quat_matrix,matrix_quat as _matrix_quat,pauli_axis,
    axis_from_matrix as _axis_from_matrix,axis_to_su2,rotation,
    circle_sqrt,tri_matrix,block_diag,signed_kak)
from .exact_invariants import require_checks
from .exact_scalar import real_from_identity, sqrt_nonnegative

# Every call below acts on an established SU(2) matrix or a conjugated Pauli
# observable. These identities preserve the exact value without projecting it.
def matrix_quat(a):return _matrix_quat(a,known_quaternion=True)
def axis_from_matrix(a):return _axis_from_matrix(a,known_hermitian=True)

EX=ar.matrix([1,0,0]);EY=ar.matrix([0,1,0]);EZ=ar.matrix([0,0,1])

def _notify(progress,event,**data):
    if progress is not None:progress('left_'+event,data)

def _tol(tolerance):
    if tolerance not in (None,0):
        raise ValueError("Exact recovery does not accept a numerical zero tolerance")
    return ar.mpf(0)

def _norm2(v):
    # All vectors in Sections 6--7 are real quaternion/Bloch coordinates.
    # Squaring them directly avoids unnecessary algebraic absolute values.
    return ar.fsum(ar.mpf(x)*ar.mpf(x) for x in v)

def _norm(v):return sqrt_nonnegative(_norm2(v),identity='sum of squared real vector coordinates')

def _nonzero(v):return any(x!=0 for x in v)

def _circle_direction(x,y,tol):
    x,y=ar.mpf(x),ar.mpf(y)
    n2=x*x+y*y
    return ar.mpc(1) if n2==0 else ar.mpc(x,y)/sqrt_nonnegative(n2,identity='real direction norm')

def _double_angle(a,b,tol):
    # Equation6.16: a*cos(2t)+b*sin(2t)=0.
    return circle_sqrt(_circle_direction(b,-a,tol))

def _perpendicular(a,b=None,tol=None):
    tol=_tol(tol);a=ar.matrix(a);b=ar.matrix([0,0,0]) if b is None else ar.matrix(b)
    c=cross(a,b)
    if _nonzero(c):return unit(c)
    normal=a if _nonzero(a) else b
    if not _nonzero(normal):return ar.matrix(EX)
    axis=min(range(3),key=lambda j:(abs(normal[j]),j));coordinate=ar.matrix([int(j==axis) for j in range(3)])
    return unit(cross(normal,coordinate))

def _symmetric_su2_sqrt(g,tol):
    q=matrix_quat(g);v=ar.matrix([q[1],q[2],q[3]])
    if not _nonzero(v):
        return ar.eye(2) if q[0]>=0 else ar.j*Z
    # For a noncentral unit quaternion, the source principal half-circle has
    # c=sqrt((1+q0)/2)>0 and s=||v||/(2c). Cancel ||v|| before forming
    # (v/||v||)*s. Both source central branches are retained above.
    c=sqrt_nonnegative((1+q[0])/2,
                      identity='noncentral unit quaternion has scalar coordinate greater than -1')
    return quat_matrix([c]+[x/(2*c) for x in v])

def _su2_sqrt_axis(g,tol,default_axis=EZ):
    q=matrix_quat(g);v=ar.matrix([q[1],q[2],q[3]]);n=_norm(v)
    axis=v/n if n>tol else ar.matrix(default_axis)
    z2=ar.mpc(q[0],n);z=circle_sqrt(z2)
    half=(quat_matrix([ar.re(z)]+[x/(2*ar.re(z)) for x in v])
          if n>tol else rotation(pauli_axis(axis),z))
    return half,axis,z

def _frame_su2(x_axis,z_axis,tol):
    """L Z L†=z.sigma and L X L†=x.sigma by the same algebraic circle rules."""
    x=ar.matrix(x_axis);z=ar.matrix(z_axis);base=axis_to_su2(z,known_unit=True)
    x0=axis_from_matrix(base*X*base.H);y0=axis_from_matrix(base*Y*base.H)
    phase=circle_sqrt(_circle_direction(dot(x,x0),-dot(x,y0),tol))
    return base*rotation(Z,phase)

def _correlations(g):
    return ar.matrix([[trace(g*kron(a,b))/4 for b in PAULI] for a in PAULI])

def _hermitian_coefficients(g):
    def real_trace(a):
        return real_from_identity(trace(a),identity='trace of a product of Hermitian matrices')
    a=ar.matrix([real_trace(g*kron(p,I2))/4 for p in PAULI])
    b=ar.matrix([real_trace(g*kron(I2,p))/4 for p in PAULI])
    t=_correlations(g)
    t=ar.matrix([[real_from_identity(t[i,j],identity='Hermitian Pauli correlation')
                  for j in range(3)] for i in range(3)])
    return a,b,t

def _rank_one_row(t,tol):
    row=max(range(t.rows),key=lambda i:(_norm2([t[i,j] for j in range(t.cols)]),-i))
    v=ar.matrix([t[row,j] for j in range(t.cols)])
    if not _nonzero(v):return ar.zeros(t.rows,1),ar.matrix(EX)
    right=unit(v);left=t*right
    return left,right

def _cartan(circles):
    return rotation(kron(X,X),circles[0])*rotation(kron(Y,Y),circles[1])*rotation(kron(Z,Z),circles[2])

def word_matrix(word):
    out=ar.eye(8)
    for item in word:
        if item['kind']=='local':factor=kron(*item['gates'])
        elif item['kind']=='tri':factor=tri_matrix(*item['axes'],*item['circles'])
        else:raise ValueError('Unknown word kind')
        out=out*factor
    return out

def marker_candidates(kak):
    """The deterministic28-item repair menu5.28 in its displayed order."""
    r=matrix_quat(kak['R2']*kak['L2']);zs=kak['circles'];out=[]
    for k in range(4):out.append({'kind':'quaternion','coordinate':k,'distance':abs(r[k])})
    for i in range(3):
        for j in range(i+1,3):
            for turn in range(4):
                for sign in (1,-1):
                    other=zs[j] if sign==1 else ar.conj(zs[j])
                    out.append({'kind':'circle','pair':(i,j),'quarter_turn':turn,'conjugate_sign':sign,
                                'distance':abs(zs[i]-ar.j**turn*other)})
    return out

def prepare_left(Q0,Q1,alpha=0,kak_data=None,tolerance=None,*,verify_identities=True,
                 initial_relative=None,progress=None):
    """Sections7.1--7.3 up to the common V, independent of the right recovery.

    Requires exact SU(4) left factors on/within alpha of the source's repair menu. Coarse data
    are explicitly edited; Q0 is retained and Q1 is reconstructed from the edited
    relative matrix. The positive alpha allowance is also used for nonzero-circle
    regularization7.2. Returns all data needed by finish_left(state,mR).
    """
    tol=_tol(tolerance);alpha=ar.mpf(alpha);Q0=as_matrix(Q0);Q1=as_matrix(Q1)
    if alpha<0:raise ValueError('alpha must be nonnegative')
    # Reuse a supplied exact relative factorization or signed KAK. The source
    # selected cross proves this value before eigenvector norm fields expand.
    # Dense debug checks independently compare a supplied value to Q1 Q0†.
    if initial_relative is not None:
        relative=as_matrix(initial_relative)
        if relative.shape!=(4,4):raise ValueError('LEFT relative must be4by4')
        if verify_identities and relative!=Q1*Q0.H:
            raise ArithmeticError('Supplied exact LEFT relative differs from Q1 Q0 dagger')
    else:
        relative=(Q1*Q0.H if kak_data is None or verify_identities else None)
    _notify(progress,'initial_kak_started')
    kak=dict(signed_kak(relative,verify_identities=verify_identities,
        known_special_unitary=True,
        progress=lambda event,data:_notify(progress,'initial_kak_'+event,**data))
        if kak_data is None else kak_data)
    _notify(progress,'initial_kak_completed')
    for name in ('L1','L2','R1','R2'):kak[name]=as_matrix(kak[name])
    zs=list(map(ar.mpc,kak['circles']));kak['circles']=tuple(zs)
    initial_kak_residual=(frob(kron(kak['L1'],kak['L2'])*_cartan(zs)*kron(kak['R1'],kak['R2'])-relative) if verify_identities else None)
    candidates=marker_candidates(kak);chosen=min(enumerate(candidates),key=lambda p:(p[1]['distance'],p[0]))[1]
    if chosen['distance']>alpha+tol:
        raise ValueError('Selected left data are outside the manuscript7.1 repair allowance')
    if chosen['kind']=='quaternion':
        r=matrix_quat(kak['R2']*kak['L2']);r[chosen['coordinate']]=0
        r=unit(r);kak['R2']=quat_matrix(r)*kak['L2'].H
        independent=list(range(3));copy_relation=None
    else:
        i,j=chosen['pair'];turn=chosen['quarter_turn'];sign=chosen['conjugate_sign']
        zs[i]=ar.j**turn*(zs[j] if sign==1 else ar.conj(zs[j]))
        independent=[k for k in range(3) if k!=i];copy_relation=(i,j,turn,sign)
    rotations=[]
    for index in independent:
        accepted=False
        for trial in range(9):
            t=trial*alpha/ar.mpf(2)**14;rho=(1+ar.j*t)**2/(1+t*t)
            trial_z=zs[index]*rho;trial_circles=list(zs);trial_circles[index]=trial_z
            affected=[index]
            if copy_relation is not None:
                i,j,turn,sign=copy_relation
                trial_circles[i]=ar.j**turn*(trial_circles[j] if sign==1 else ar.conj(trial_circles[j]))
                if index==j:affected.append(i)
            if all(abs(ar.re(trial_circles[k]))>tol and abs(ar.im(trial_circles[k]))>tol for k in affected):
                zs=trial_circles;rotations.append({'circle':index,'trial':trial,'rotation':rho});accepted=True;break
        if not accepted:
            raise ArithmeticError('Section7.1 exact nine-rotation menu exhausted; alpha must be positive')
    dc=_cartan(zs);edited_relative=kron(kak['L1'],kak['L2'])*dc*kron(kak['R1'],kak['R2'])
    edited_Q1=edited_relative*Q0
    sa,sb,sc=map(ar.im,zs);ca,cb,cc=map(ar.re,zs)
    weights=ar.matrix([sa*cb*sc,sa*sb*cc,-ca*cb*cc,ca*sb*sc])
    basis=(I2,ar.j*X,ar.j*Y,ar.j*Z)
    ell=ar.matrix([matrix_quat(kak['L2']*e*kak['R2'].conjugate())[2] for e in basis])
    support=ar.zeros(4,1)
    if chosen['kind']=='quaternion':
        index=(2,3,0,1)[chosen['coordinate']];support[index]=1;support_indices=(index,)
    else:
        pairs={(0,1):((0,3),(1,2)),(0,2):((1,3),(0,2)),(1,2):((0,1),(2,3))}[tuple(chosen['pair'])]
        matched=next((pair for pair in pairs if weights[pair[0]]**2==weights[pair[1]]**2),None)
        if matched is None:
            raise ArithmeticError('Exact Cartan copy relation has no equal-squared-weight support pair')
        i,j=matched
        if ell[i]==0 and ell[j]==0:support[i]=1
        else:
            norm=_norm([ell[i],ell[j]]);support[i]=ell[j]/norm;support[j]=-ell[i]/norm
        support_indices=(i,j)
    if any(weights[i]==0 for i in support_indices):raise ArithmeticError('The selected support has a zero Cartan weight')
    bvec=ar.matrix([(1 if weights[i]>0 else -1)*support[i] for i in range(4)])
    F0=kak['L1']*quat_matrix(bvec)*kak['R1'].conjugate()
    F1=kak['L2']*quat_matrix(support)*kak['R2'].conjugate()
    Sy=kron(Y,Y);K=Sy*Q0.T*kron(F0,F1).H*edited_Q1
    tk=ar.re(trace(K))/4;wk=ar.im(trace(kron(Z,Z)*K))/4
    zV=circle_sqrt(_circle_direction(wk,tk,tol));V=rotation(kron(Z,Z),zV);Kstar=V*K*V
    checks={'identity_verification':'not_requested'}
    if verify_identities:
        qbqv=kron(quat_matrix(bvec),quat_matrix(support))
        checks={'kak_input':initial_kak_residual,
          'repair_frobenius':frob(edited_Q1-Q1),'support_orthogonality':abs(dot(ell,support)),
          'support_identity_7_9':frob(dc.H*qbqv*dc-qbqv.T),'F1_symmetry':frob(F1-F1.T),
          'spin_symmetry':frob(Sy*K.T*Sy-K),'real_trace_after_V':abs(ar.re(trace(Kstar))),
          'V_unitarity':frob(V.H*V-ar.eye(4))}
        require_checks(checks,nonzero_fields=('repair_frobenius',))
        if alpha>0 and not checks['repair_frobenius']<3*alpha:
            raise ArithmeticError('Exact left edit exceeds the Section 7.1 bound')
    kak['circles']=tuple(zs)
    return {'Q0':Q0,'Q1':edited_Q1,'original_Q1':Q1,'relative':edited_relative,'kak':kak,
      'F0':F0,'F1':F1,'K':K,'Kstar':Kstar,'V':V,'zV':zV,'support':support,'b':bvec,
      'weights':weights,'ell':ell,'repair':chosen,'circle_regularizations':rotations,
      'alpha':alpha,'declared_repair_allowance':3*alpha,'checks':checks,'diagnostics':checks,'tolerance':tol,
      'initial_relative_evaluation':{
          'supplied_source_relative':initial_relative is not None,
          'supplied_relative_identity_checked':bool(initial_relative is not None and verify_identities),
          'identity_status':('expanded_equality_checked' if initial_relative is not None and verify_identities
                             else 'caller_source_factorization_premise' if initial_relative is not None
                             else 'formed_directly_or_supplied_signed_KAK')},
      'arithmetic':'exact algebraic scalars; exact zero and sign predicates'}

def conjugate_pair_recovery(A,conditional_y_circle=1,tolerance=None,*,verify_identities=True,
                            progress=None):
    """Sections7.5--7.7 for diag(A,conj(A)), retaining conditional endpoint7.29.

    The optional conditional Y factor multiplies the lowercontrol branch before
    the conjugate pair. Its diagonal phases are absorbed into the four-sector
    triangle, not charged as a fourth interaction.
    """
    _notify(progress,'conjugate_observable_started')
    tol=_tol(tolerance);A=as_matrix(A);O=A.H*kron(Y,I2)*A;a,b,t=_hermitian_coefficients(O)
    # If [A,ZZ]=0, the observable anticommutes with ZZ. Hence b_z=0,
    # T_yx=T_yy=0 and nonzero b_x implies m=+/-Z, z_o^2=-i.
    parity=preserves_parity(A) and b[0]!=0
    if parity:b[2]=0
    mvec=ar.matrix([b[2],0,-b[0]]);m=unit(mvec) if _nonzero(mvec) else ar.matrix(EX)
    bn=_norm(b)
    if parity:zo=(1-ar.j)/ar.sqrt(2)
    else:zo=_double_angle(bn,dot(b/bn,cross(m,t.T*EY)),tol) if bn>tol else ar.mpc(1)
    E=rotation(kron(Y,pauli_axis(m)),zo);O1=E.H*O*E;ap,bp,tp=_hermitian_coefficients(O1)
    cv,d0=_rank_one_row(tp,tol)
    zr=circle_sqrt(_circle_direction(cross(m,d0)[1],-d0[1],tol))
    R=rotation(pauli_axis(m),zr);d=axis_from_matrix(R.H*pauli_axis(d0)*R)
    an,cn=_norm(ap),_norm(cv)
    if an>tol:zaxis=unit(ap)
    elif cn>tol:zaxis=_perpendicular(cv,tol=tol)
    else:raise ArithmeticError('Unit observable lost both reduced components')
    xaxis=unit(cv) if cn>tol else _perpendicular(zaxis,tol=tol)
    L=_frame_su2(xaxis,zaxis,tol)
    _notify(progress,'conjugate_observable_frame_completed')
    zk=circle_sqrt(_circle_direction(an,-cn,tol))
    S=rotation(kron(Y,pauli_axis(d)),zk)
    Tplus=E*kron(I2,R)*kron(L,I2)*S
    Tminus=Tplus.conjugate()*kron(ar.j*Y,I2)
    J0=(1+ar.j)/ar.sqrt(2);f=rotation(X,J0);n0=axis_from_matrix(L.H*Y*L)
    transported=kron(f.H,I2)*A*Tplus
    B0=transported[:2,:2];B1=transported[2:,2:]
    _notify(progress,'conjugate_sector_transport_completed')
    # The nonzero a-prime and c axes lie in the YZ plane. The resulting
    # block identity B1=+/-Z B0 gives opposite determinants in {i,-i}.
    # Their product is one because the source A and all transports are SU(4).
    parity=parity and an>tol and cn>tol
    if parity:
        signs=[]
        for block in (B0,B1):
            lo,hi=bounds(ar.det(block).imag,5)
            if lo<=0<=hi:raise ArithmeticError('Parity determinant could not be isolated')
            signs.append(1 if lo>0 else -1)
        if signs[0]!=-signs[1]:raise ArithmeticError('Parity phase signs disagree')
        phase0,phase1=[circle_sqrt(ar.mpc(0,t)) for t in signs]
        if verify_identities and (ar.det(A)!=1 or ar.det(B0)!=phase0**2 or ar.det(B1)!=phase1**2):
            raise ArithmeticError('Literal parity determinant check failed')
    else:phase0=circle_sqrt(ar.det(B0));phase1=circle_sqrt(ar.det(B1))
    # The transported blocks are unitary. Their selected determinant roots
    # lie exactly on the unit circle, so reciprocal equals conjugate.
    A2=B0*ar.conj(phase0);B2=B1*ar.conj(phase1)
    rel=A2.H*B2;relvec=matrix_quat(rel)[1:]
    zbeta,beta_proof=exact_left_beta(cross(d,relvec)[1],-relvec[1],ar=ar,
        sqrt_nonnegative=sqrt_nonnegative,with_evidence=True)
    _notify(progress,'retained_beta',chart=beta_proof['chart'],parity_reduction=parity)
    Ebeta=rotation(pauli_axis(d),zbeta);V0=A2*Ebeta;W0=B2*Ebeta
    rq=matrix_quat(V0.H*W0);sq=matrix_quat(V0.H*V0.conjugate());e=cross(EY,d)
    rd=dot(rq[1:],d);re=dot(rq[1:],e);sd=dot(sq[1:],d);se=dot(sq[1:],e)
    # In the parity case r=+/-i V0^dagger Z V0 is traceless. Its
    # symmetry implies [r,s]=0, so the first coefficient of (7.44) vanishes.
    if verify_identities and parity and (rq[0]!=0 or sd*re-se*rd!=0):
        raise ArithmeticError('Parity conjugate-sector identity failed')
    zt=_double_angle(0 if parity else sd*re-se*rd,-sq[0]*re+se*rq[0],tol)
    Et=rotation(pauli_axis(d),zt)
    _notify(progress,'conjugate_sector_alignment_completed')
    Ap=V0*Et;Bp=W0*Et.H;Cp=W0.conjugate()*Et;Dp=V0.conjugate()*Et.H
    relB=Ap.H*Bp;relC=Ap.H*Cp
    rb=matrix_quat(relB);rc=matrix_quat(relC)
    hb=ar.matrix(rb[1:]);hc=ar.matrix(rc[1:])
    h=unit(hb) if _nonzero(hb) else unit(hc) if _nonzero(hc) else ar.matrix(EZ)
    # sin(2t)=0 on this branch. The unit vector of the traceless relative
    # is the chosen positive h, so the principal circle zB is J0.
    if verify_identities and parity and (rb[0]!=0 or dot(hb,h)!=1):
        raise ArithmeticError('Parity relative-B check failed')
    zB=J0 if parity else circle_sqrt(_circle_direction(rb[0],dot(hb,h),tol))
    zC=circle_sqrt(_circle_direction(rc[0],dot(hc,h),tol))
    HB=rotation(pauli_axis(h),zB);HC=rotation(pauli_axis(h),zC);F=Ap*HB*HC
    # Include both transported-sector phases7.40 and conditionalendpoint7.29.
    ey=ar.mpc(conditional_y_circle)
    phases=(phase0,phase1,ar.j*ar.conj(phase1)*ey,-ar.j*ar.conj(phase0)*ar.conj(ey))
    u=circle_sqrt(phases[0]*phases[1]);v=circle_sqrt(phases[0]*phases[2]);w=phases[0]*ar.conj(u*v)
    Uplus=rotation(Z,ar.conj(zt))*rotation(Y,ar.conj(zk))
    Uminus=rotation(Z,zt)*rotation(Y,zk)
    J,axisJ,zJ=_su2_sqrt_axis(Uplus*Uminus.H,tol)
    Cm=J.H*Uplus
    _notify(progress,'conjugate_word_assembly_started')
    word=[
      {'kind':'local','gates':[rotation(Z,u),f*rotation(Z,v),F]},
      {'kind':'tri','axes':(EZ,h),'circles':(w,ar.conj(zC),ar.conj(zB))},
      {'kind':'tri','axes':(axisJ,d),'circles':(ar.mpc(1),ar.conj(zbeta),zJ)},
      {'kind':'local','gates':[I2,Cm*rotation(pauli_axis(n0),ar.conj(J0)),I2]},
      {'kind':'tri','axes':(n0,m),'circles':(J0,ar.conj(zr),ar.conj(zo))},
      {'kind':'local','gates':[I2,L.H,I2]},
    ]
    matrix=target=None
    checks={'identity_verification':'not_requested'}
    if verify_identities:
        target=block_diag(A,kron(rotation(Y,ey),I2)*A.conjugate())
        matrix=word_matrix(word)
        transfer_word=kron(I2,S.H)*kron(I2,rotation(pauli_axis(n0),ar.conj(J0)),I2)*tri_matrix(n0,m,J0,ar.conj(zr),ar.conj(zo))*kron(I2,L.H,I2)
        expected_sectors=block_diag(B0,B1,ar.j*B1.conjugate(),-ar.j*B0.conjugate())
        actual_sectors=block_diag(kron(f.H,I2)*A*Tplus,kron(f.H,I2)*A.conjugate()*Tminus)
        checks={'observable_second_term_removed':_norm(bp),'observable_rank_one':frob(tp-cv*d0.T),
          'real_plane_d':abs(d[1]),'observable_reduction':frob(Tplus.H*O*Tplus-kron(Z,I2)),
          'transport_two_layer_7_38':frob(transfer_word-block_diag(Tplus.H,Tminus.H)),
          'transport_sector_7_39':frob(actual_sectors-expected_sectors),
          'relative_commutator_7_47':frob(relB*relC-relC*relB),'fourth_sector_7_47':frob(Dp-Cp*Ap.H*Bp),
          'phase_product':abs(ar.fprod(phases)-1),'compensation_7_55':frob(J.H*Cm-Uminus),
          'full_conjugate_pair':frob(matrix-target)}
        require_checks(checks)
    return {'beta_chart':beta_proof,'parity_reduction':parity,'word':word,'word_matrix_order':word,'word_chronological':list(reversed(word)),
      'matrix':matrix,'target_matrix':target,'interaction_count':3,
      'checks':checks,'diagnostics':checks,'m':m,'d':d,'n0':n0,'zo':zo,'zr':zr,'zk':zk,'zbeta':zbeta,'zt':zt,
      'Tplus':Tplus,'Tminus':Tminus,'S':S,'L':L,'B0':B0,'B1':B1,'phase_sectors':phases,
      'four_sector_axis':h,'middle_triangle_12_circle':ar.mpc(1)}

def finish_left(state,mR,tolerance=None,*,verify_identities=True,progress=None):
    """Finish7.3 using supplied mR, then recover three counted triangles7.4--7.7."""
    _notify(progress,'shared_axis_started')
    tol=_tol(tolerance if tolerance is not None else state.get('tolerance'))
    Kstar=state['Kstar'];tau=ar.im(trace(Kstar))/4;ct=_correlations(Kstar)
    R=ar.matrix([[ar.re(ct[i,j]) for j in range(3)] for i in range(3)])
    T=ar.matrix([[ar.im(ct[i,j]) for j in range(3)] for i in range(3)])
    if _nonzero(T):
        col=max(range(3),key=lambda j:(_norm2(T[:,j]),-j));p=unit(T[:,col]);tq=T.T*p;dcoef=_norm(tq);q=tq/dcoef
        mL=_perpendicular(q,cross(EZ,mR),tol);uv=R*cross(q,mL)
        nL=_perpendicular(p,tau*cross(uv,p)+dcoef*R*mL,tol)
        k=dot(nL,cross(uv,p));zL=circle_sqrt(_circle_direction(-k,dcoef,tol));branch='rank_one_imaginary'
    else:
        col=max(range(3),key=lambda j:(_norm2(R[:,j]),-j));nv=R[:,col]
        nL=unit(nv) if _nonzero(nv) else ar.matrix(EX);vv=R.T*nL
        mL=ar.matrix(EZ);zL=circle_sqrt(_circle_direction(vv[2],tau,tol));branch='zero_imaginary'
    _notify(progress,'shared_axis_completed',branch=branch)
    EL=rotation(kron(pauli_axis(nL),pauli_axis(mL)),zL);sandwich=EL.H*Kstar*EL.H
    corr=_correlations(sandwich);corr=ar.matrix([[ar.re(corr[i,j]) for j in range(3)] for i in range(3)])
    col=max(range(3),key=lambda j:(_norm2(corr[:,j]),-j));x=unit(corr[:,col]);y=unit(corr.T*x)
    Ga=Y*pauli_axis(x);Gb=Y*pauli_axis(y)
    Ap=state['Q0']*state['V']*EL.H;Am=state['Q1']*state['V']*EL.H
    _notify(progress,'endpoint_halves_started')
    F0=state['F0'];F1=state['F1'];fq=matrix_quat(F0)
    cc=sqrt_nonnegative(fq[0]**2+fq[1]**2+fq[3]**2,identity='three real quaternion squares')
    C0=_symmetric_su2_sqrt(quat_matrix([fq[0]/cc,fq[1]/cc,0,fq[3]/cc]),tol) if cc>tol else ar.eye(2)
    C1=_symmetric_su2_sqrt(F1,tol);Da=_symmetric_su2_sqrt(Ga,tol);Db=_symmetric_su2_sqrt(Gb,tol)
    e_circle=ar.mpc(cc,fq[2]);C=kron(C0,C1);D=kron(Da,Db);A=C.H*Ap*D.H
    _notify(progress,'endpoint_halves_completed')
    reduced=conjugate_pair_recovery(A,e_circle,tol,verify_identities=verify_identities,
                                   progress=progress);word=[dict(x) for x in reduced['word']]
    left=word[0]['gates'];word[0]={'kind':'local','gates':[left[0],C0*left[1],C1*left[2]]}
    right=word[-1]['gates'];word[-1]={'kind':'local','gates':[right[0],right[1]*Da,right[2]*Db]}
    matrix=target=None
    checks={'identity_verification':'not_requested'}
    if verify_identities:
        matrix=word_matrix(word);target=block_diag(Ap,Am)
        checks=dict(reduced['checks']);checks.update({
          'EL_sandwich_product_7_23':frob(sandwich-kron(pauli_axis(x),pauli_axis(y))),
          'conjugation_relation_7_25':frob(Am-kron(F0,F1)*Ap.conjugate()*kron(Ga,Gb)),
          'endpoint_factorization_7_28':frob(Am-C*kron(rotation(Y,e_circle),I2)*A.conjugate()*D),
          'm_axis_coplanarity':abs(dot(cross(mL,mR),EZ)),
          'full_left_matrix':frob(matrix-target)})
        require_checks(checks)
    diagnostics=dict(checks,beta_chart=reduced['beta_chart'],parity_reduction=reduced['parity_reduction'])
    return {'word':word,'word_matrix_order':word,'word_chronological':list(reversed(word)),
      'matrix':matrix,'target_matrix':target,'interaction_count':3,
      'EL':EL,'E_L':EL,'n_L':nL,'m_L':mL,'zL':zL,'nL':nL,'mL':mL,'V':state['V'],'zV':state['zV'],
      'Q0':state['Q0'],'Q1':state['Q1'],'checks':checks,'diagnostics':diagnostics,'branch':branch,
      'conjugate_recovery':reduced,'conditional_y_circle':e_circle,
      'middle_triangle_12_circle':ar.mpc(1),
      'arithmetic':'exact algebraic scalars; exact zero and sign predicates'}
