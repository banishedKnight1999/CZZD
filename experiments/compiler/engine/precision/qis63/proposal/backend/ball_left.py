"""Adapted v17 §7 recovery with direct signed support over outward dyadic intervals.

Each comparison must separate, or be a point equality.  No tolerance and
no midpoint comparisons are used.  Identities below use the source
premises Q0,Q1 in SU(4), a signed KAK of Q1 Q0*, and real unit m_R.
"""
from balls import *
from author_qis.exact_branch_beta import beta_direction


def _zero_from_identity(x,reason):
    """An external proof licenses exact zero. A disjoint ball refutes the input."""
    if x.lo>0 or x.hi<0:raise ArithmeticError('LEFT contradicts '+reason)
    return q(0)


def _nz(v):
    """A vector is nonzero if at least one real coordinate excludes zero."""
    values=list(v)
    if any(x.lo>0 or x.hi<0 for x in values):return True
    if all(x.lo==x.hi==0 for x in values):return False
    raise Unresolved('LEFT unresolved zero vector')


def _first(values,largest=False):
    """Recover the source index, preserving the first index on exact ties."""
    values=list(values)
    if largest:values=[-x for x in values]
    k=min(range(len(values)),key=lambda i:values[i].hi)
    for i,x in enumerate(values):
        if i==k or values[k].hi<x.lo:continue
        if values[k].hi==x.lo and k<i:continue
        raise Unresolved('LEFT unresolved extremum, candidates '+str((k,i)))
    return k


def _perp(a,b):
    v=cross(a,b)
    if _nz(v):return unit(v)
    if _nz(a):n=a
    elif _nz(b):n=b
    else:return vec([1,0,0])
    j=_first([x*x for x in n])
    return unit(cross(n,vec([int(i==j) for i in range(3)])))


def _columns(t):
    return _first([dot(z,z) for z in t.T],largest=True)


def _correlations(A):
    return np.array([[tr(A@kron(a,b))/4 for b in P] for a in P],dtype=object)


def _real(A):
    return np.array([[x.real for x in row] for row in A],dtype=object)


def _imag(A):
    return np.array([[x.imag for x in row] for row in A],dtype=object)


def _cartan(zs):
    out=eye(4)
    for p,z in zip(P,zs):
        out=out@rot(kron(p,p),z)
    return out


def _marker(kak):
    """Ordered 28-item menu of v17, with squared distances for comparison."""
    r=quat(kak['R2']@kak['L2'])
    candidates=[(x**2,dict(kind='quaternion',coordinate=k)) for k,x in enumerate(r)]
    zs=kak['circles']
    for i in range(3):
        for j in range(i+1,3):
            for turn in range(4):
                for sign in (1,-1):
                    z=zs[i]-(I**turn)*(zs[j] if sign==1 else zs[j].conjugate())
                    candidates.append((z.real**2+z.imag**2,
                        dict(kind='circle',pair=(i,j),quarter_turn=turn,conjugate_sign=sign)))
    index=_first(x[0] for x in candidates)
    dist2,chosen=candidates[index]
    return dict(**chosen,distance_squared=dist2,index=index)


def _copy(zs,rel):
    i,j,k,s=rel
    zs[i]=(I**k)*(zs[j] if s==1 else zs[j].conjugate())


def prepare_left(Q0,Q1,alpha,*,kak_data=None):
    """§7.1–7.3, through the common V (7.14)."""
    if kak_data is None:
        from ball_kak import signed_kak
        kak_data=signed_kak(Q1@dag(Q0))
    kk=dict(kak_data)
    alpha=q(alpha)
    if alpha.sign()<0:raise ValueError('Negative marker allowance')
    chosen=_marker(kk)
    if (chosen['distance_squared']-alpha*alpha).sign()>0:
        raise ArithmeticError('LEFT edit outside the source allowance')
    zs=list(kk['circles'])
    rel=None
    if chosen['kind']=='quaternion':
        r=quat(kk['R2']@kk['L2'])
        r[chosen['coordinate']]=q(0)
        kk['R2']=qmat(unit(r))@dag(kk['L2'])
    else:
        rel=(*chosen['pair'],chosen['quarter_turn'],chosen['conjugate_sign'])
        _copy(zs,rel)
    kk['circles']=tuple(zs)
    relative=kron(kk['L1'],kk['L2'])@_cartan(zs)@kron(kk['R1'],kk['R2'])
    edited=relative@Q0
    ell=vec([quat(kk['L2']@e@kk['R2'].conjugate())[2]
             for e in (I2,X*I,Y*I,Z*I)])
    v=vec([0]*4)
    if rel is None:
        v[(2,3,0,1)[chosen['coordinate']]]=q(1)
        bvec=v.copy()
    else:
        # D(q(b) tensor q(v))D* = (q(b) tensor q(v))^T by the
        # angle relation alone, even if all of the old weights vanish.
        i,j,turn,sign=rel
        a,b={(0,1):((0,3),(1,2)),(0,2):((1,3),(0,2)),
             (1,2):((0,1),(2,3))}[i,j][turn%2]
        if not _nz([ell[a],ell[b]]):v[a]=q(1)
        else:
            vn=norm(vec([ell[a],ell[b]]))
            v[a],v[b]=ell[b]/vn,-ell[a]/vn
        bvec=v.copy()
        bvec[b]=sign*v[b]
    F0=kk['L1']@qmat(bvec)@kk['R1'].conjugate()
    F1=kk['L2']@qmat(v)@kk['R2'].conjugate()
    K=kron(Y,Y)@Q0.T@dag(kron(F0,F1))@edited
    ZZ=kron(Z,Z)
    zV=circle_sqrt(pair(tr(ZZ@K).imag/4,tr(K).real/4))
    V=rot(ZZ,zV)
    return dict(Q0=Q0,Q1=edited,original_Q1=Q1,relative=relative,
                declared_repair_allowance=3*alpha,
                F0=F0,F1=F1,K=K,Kstar=V@K@V,zV=zV,V=V,
                support=v,b=bvec,ell=ell,kak=kk,repair=chosen,alpha=alpha,
                identities=['Direct signed support relation without a nonzero-weight assumption',
                  '7.10-7.12: F1 symmetric, K spin symmetric',
                  '7.13-7.15: Re tr(VKV)=0'])


def _sym(a):
    """Principal symmetric square root of a symmetric SU(2), with −I pole."""
    r=quat(a)
    # The source deals with the two central cases separately. At +I the
    # noncentral formula extends exactly to I. At −I the source takes iZ.
    t=(1+r[0])/2
    if t.sign()==0:return Z*I
    u=sqrt(t)
    # Symmetric quaternion -> the coefficient of iY vanishes identically.
    return qmat(vec([u,r[1]/(2*u),_zero_from_identity(r[2],'symmetric SU2'),r[3]/(2*u)]))


def _coeff(O):
    a=vec([tr(O@kron(p,I2)).real/4 for p in P])
    b=vec([tr(O@kron(I2,p)).real/4 for p in P])
    return a,b,_real(_correlations(O))


def _beta(x,y):
    """v17 exact_branch_beta chart with the original 1/16 floor decision.

    For ordinary selected algebraic reals, the lower endpoint of the
    four-bit interval is floor(16*x)/16. Widening to 1/64 does not change
    that endpoint, so the source test is exactly x >= −1/2.
    """
    # The optional DAG backend accepts *any* enclosing 1/16 interval.
    # A different chart can change the root only on the lower semicircle
    # with x in [-1/2,-7/16). Record whether this is excluded. The callback
    # follows the ordinary selected algebraic number chart in every case.
    evidence={}
    def interval(t,bits):
        lo,hi=t.bounds()
        if hi-lo>Fraction(1,1<<bits):
            raise Unresolved('LEFT beta chart enclosure too wide')
        (t+Fraction(1,2)).sign()
        evidence['same_root_all_enclosures']=(
            hi<Fraction(-1,2) or lo>=Fraction(-7,16) or y.lo>0)
        return lo,hi
    (a,b),proof=beta_direction(x,y,one=q(1),interval=interval,
        sqrt_nonnegative=lambda t,identity:sqrt(t),is_zero=lambda t:t.sign()==0,
        with_evidence=True)
    proof.update(evidence)
    if proof['chart']=='identity':proof['same_root_all_enclosures']=True
    return c(a,b),proof


def _four_sectors(A2,B2,d):
    """Literal formulas (7.42)–(7.49) with retained beta sign."""
    EY=vec([0,1,0]);e=cross(EY,d)
    rel=quat(dag(A2)@B2)
    zbeta,proof=_beta(cross(d,rel[1:])[1],-rel[2])
    E=rot(axis(d),zbeta)
    V=A2@E;W=B2@E
    r=quat(dag(V)@W);s=quat(dag(V)@V.conjugate())
    re=dot(r[1:],e);rd=dot(r[1:],d)
    se=dot(s[1:],e);sd=dot(s[1:],d)
    zt=circle_sqrt(pair(-s[0]*re+se*r[0],se*rd-sd*re))
    T=rot(axis(d),zt)
    Ap=V@T;Bp=W@dag(T);Cp=W.conjugate()@T
    rb=quat(dag(Ap)@Bp);rc=quat(dag(Ap)@Cp)
    # The first relative is a symmetric sandwich by (7.42). By (7.44)
    # Ap† Ap* commutes with relB* so their product relC is symmetric too.
    hb=vec([rb[1],_zero_from_identity(rb[2],'7.42'),rb[3]])
    hc=vec([rc[1],_zero_from_identity(rc[2],'7.44–48'),rc[3]])
    if _nz(hb):h=unit(hb)
    elif _nz(hc):h=unit(hc)
    else:h=vec([0,0,1])
    zB=circle_sqrt(pair(rb[0],dot(hb,h)))
    zC=circle_sqrt(pair(rc[0],dot(hc,h)))
    F=Ap@rot(axis(h),zB)@rot(axis(h),zC)
    return dict(zbeta=zbeta,beta_chart=proof['chart'],beta_evidence=proof,
                zt=zt,h=h,zB=zB,zC=zC,F=F)


def _conjugate(A,ey):
    """Conjugate-pair recovery (7.30)–(7.55)."""
    EX=vec([1,0,0]);EY=vec([0,1,0]);EZ=vec([0,0,1])
    O=dag(A)@kron(Y,I2)@A
    a,b,t=_coeff(O)
    mv=vec([b[2],0,-b[0]])
    m=unit(mv) if _nz(mv) else EX
    if _nz(b):
        bn=norm(b)
        zo=circle_sqrt(pair(dot(b/bn,cross(m,t.T@EY)),-bn))
    else:zo=c(1)
    E=rot(kron(Y,axis(m)),zo)
    ap,bp,tp=_coeff(dag(E)@O@E)
    # By (7.31-34), b'=0, T'=cv d0^T and rank T' is at most one.
    row=tp[_columns(tp.T)]
    if _nz(row):d0=unit(row);cv=tp@d0
    else:d0=EX;cv=vec([0,0,0])
    zr=circle_sqrt(pair(cross(m,d0)[1],-d0[1]))
    R=rot(axis(m),zr)
    rd=axis_of(dag(R)@axis(d0)@R)
    d=vec([rd[0],_zero_from_identity(rd[1],'7.35'),rd[2]])
    an=norm(ap);cn=norm(cv)
    if _nz(ap):zaxis=unit(ap)
    elif _nz(cv):zaxis=_perp(cv,vec([0,0,0]))
    else:raise ArithmeticError('Unit observable lost both frame axes')
    xaxis=unit(cv) if _nz(cv) else _perp(zaxis,vec([0,0,0]))
    base=basis(zaxis)
    x0=axis_of(base@X@dag(base));y0=axis_of(base@Y@dag(base))
    L=base@rot(Z,circle_sqrt(pair(dot(xaxis,x0),-dot(xaxis,y0))))
    zk=circle_sqrt(pair(an,-cn))
    S=rot(kron(Y,axis(d)),zk)
    Tplus=E@kron(I2,R)@kron(L,I2)@S
    r0=sqrt(q(1,2));J0=c(r0,r0)
    f=rot(X,J0);n0=axis_of(dag(L)@Y@L)
    transported=kron(dag(f),I2)@A@Tplus
    B0=transported[:2,:2];B1=transported[2:,2:]
    det0=det(B0)
    phase0=circle_sqrt(det0)
    # (7.39) gives block diagonal SU(4), hence det B1 = conjugate(det B0).
    # Principal halves are conjugates except at their common −1 pole.
    residual=det0*det(B1)-1
    for t in (residual.real,residual.imag):_zero_from_identity(t,'7.39 determinant product')
    if (1+det0.real).sign()==0:
        phase1=I;u=I
    else:
        phase1=phase0.conjugate();u=c(1)
    A2=B0*phase0.conjugate();B2=B1*phase1.conjugate()
    sector=_four_sectors(A2,B2,d)
    zbeta,zt,h,zB,zC,F=(sector[k] for k in ('zbeta','zt','h','zB','zC','F'))
    phases=(phase0,phase1,I*phase1.conjugate()*ey,-I*phase0.conjugate()*ey.conjugate())
    v=circle_sqrt(phases[0]*phases[2])
    w=phases[0]*(u*v).conjugate()
    Uplus=rot(Z,zt.conjugate())@rot(Y,zk.conjugate())
    Uminus=rot(Z,zt)@rot(Y,zk)
    r=quat(Uplus@dag(Uminus))
    # (7.52) is R_Z(-t)R_Y(2 vartheta)R_Z(-t), a symmetric product
    # whose quaternion has zero X coordinate (not the Y coordinate).
    rv=vec([_zero_from_identity(r[1],'7.52'),r[2],r[3]])
    axisJ=unit(rv) if _nz(rv) else EZ
    zJ=circle_sqrt(c(r[0],norm(rv)))
    J=rot(axis(axisJ),zJ);Cm=dag(J)@Uplus
    word=[
        dict(kind='local',gates=[rot(Z,u),f@rot(Z,v),F]),
        dict(kind='tri',axes=(EZ,h),circles=(w,zC.conjugate(),zB.conjugate())),
        dict(kind='tri',axes=(axisJ,d),circles=(c(1),zbeta.conjugate(),zJ)),
        dict(kind='local',gates=[I2,Cm@rot(axis(n0),J0.conjugate()),I2]),
        dict(kind='tri',axes=(n0,m),circles=(J0,zr.conjugate(),zo.conjugate())),
        dict(kind='local',gates=[I2,dag(L),I2])]
    return dict(word=word,m=m,d=d,n0=n0,zo=zo,zr=zr,zk=zk,zbeta=zbeta,zt=zt,
                Tplus=Tplus,S=S,L=L,B0=B0,B1=B1,phase_sectors=phases,
                four_sector_axis=h,beta_chart=sector['beta_chart'],
                beta_evidence=sector['beta_evidence'])


def finish_left(state,m_R):
    """Resume (7.15) using the RIGHT m_R, and emit the three source triangles."""
    K=state['Kstar'];tau=tr(K).imag/4
    ct=_correlations(K)
    R,T=_real(ct),_imag(ct)
    EZ=vec([0,0,1])
    if _nz(T.flat):
        j=_columns(T);p=unit(T[:,j])
        tq=T.T@p;dc=norm(tq);qv=tq/dc
        mL=_perp(qv,cross(EZ,m_R))
        uv=R@cross(qv,mL)
        nL=_perp(p,cross(uv,p)*tau+(R@mL)*dc)
        k=dot(nL,cross(uv,p))
        zL=circle_sqrt(pair(-k,dc))
        branch='rank_one_imaginary'
    else:
        j=_columns(R);nv=R[:,j]
        nL=unit(nv) if _nz(nv) else vec([1,0,0])
        mL=EZ;zL=circle_sqrt(pair((R.T@nL)[2],tau))
        branch='zero_imaginary'
    EL=rot(kron(axis(nL),axis(mL)),zL)
    corr=_real(_correlations(dag(EL)@K@dag(EL)))
    x=unit(corr[:,_columns(corr)]);y=unit(corr.T@x)
    Ga=Y@axis(x);Gb=Y@axis(y)
    Ap=state['Q0']@state['V']@dag(EL)
    fq=quat(state['F0'])
    cc=norm(vec([fq[0],fq[1],fq[3]]))
    C0=_sym(qmat(vec([fq[0]/cc,fq[1]/cc,0,fq[3]/cc]))) if cc.sign()>0 else I2
    C1=_sym(state['F1']);Da=_sym(Ga);Db=_sym(Gb)
    A=dag(kron(C0,C1))@Ap@dag(kron(Da,Db))
    reduced=_conjugate(A,c(cc,fq[2]))
    word=[dict(item) for item in reduced['word']]
    left=word[0]['gates'];word[0]=dict(kind='local',gates=[left[0],C0@left[1],C1@left[2]])
    right=word[-1]['gates'];word[-1]=dict(kind='local',gates=[right[0],right[1]@Da,right[2]@Db])
    return dict(word_matrix_order=word,word=word,n_L=nL,m_L=mL,zL=zL,EL=EL,
                V=state['V'],zV=state['zV'],Q0=state['Q0'],Q1=state['Q1'],
                branch=branch,conjugate_recovery=reduced,
                identities=list(state['identities'])+[
                   '7.16–23: rank-one sandwich and coplanarity of mL, mR and Z',
                   '7.24–27: Ga, Gb, F1 are symmetric',
                   '7.31–35: b-prime zero, rank-one T-prime and d_y=0',
                   '7.39: determinant phases multiply to one before square roots',
                   '7.42–48: both relative quaternions have zero Y coordinate',
                   '7.52–55: compensation quaternion has zero X coordinate'])
