"""Direct right axis from four quaternion pencils, with no initial KAK edit.

Regular case. At ambiguous predicates, raise instead of trusting a small
residual. The original right-sector and outer-block identities are retained.
"""
import numpy as np
from balls import (q, I, I2, P, Unresolved, vec, unit, dot, dag, det, quat,
                   tr, axis, axis_of, rot, kron, c, eye, inv, mat, circle_sqrt, qmat)
import ball_right as source


def _interpolate(values):
    # Newton interpolation at consecutive integers; exact interval operations.
    out = [q(0)]
    basis = [q(1)]
    row = list(values)
    for j in range(len(row)):
        out = source._padd(out,source._pscale(basis,row[0]))
        basis = source._pmul(basis,[q(-j),q(1)])
        row = [(b-a)/(j+1) for a,b in zip(row,row[1:])]
    return out


def _pencils(H):
    h = source._pauli_expansion_first(H)
    A, *W = [np.stack([quat(B), quat(B*(-I))],axis=1) for B in h]
    return h,A,W


def _minors(A,W,t):
    cols = [B @ t for B in W]
    return vec(det(np.column_stack([A,cols[j],cols[k]]))
               for j,k in [(1,2),(2,0),(0,1)])


def coefficient_matrix(A,W):
    p0,p1,p2 = [_minors(A,W,vec(t)) for t in ((1,0),(1,1),(0,1))]
    return np.stack([p0,p1-p0-p2,p2],axis=1)


def direct_axis(H):
    h,A,W = _pencils(H)
    if not det(coefficient_matrix(A,W)).sign():
        raise Unresolved("Singular quadratic pencil")
    M = np.array([axis_of(dag(h[0])@B + dag(B)@h[0])*2 for B in h[1:]]).T
    def point(j,t):
        return vec([1-t,t] if j == 0 else [-t,1-t])

    def X(t):
        return np.column_stack([B @ t for B in W])

    # The old degree-seven equation factors as a squared norm times
    # this 3-by-3 determinant. Only the cubic needs root isolation.
    polys = [_interpolate([det(X(point(j,q(k)))[1:]) for k in range(4)])
             for j in range(2)]
    seg,u,witness = source.select_axis_root(polys)
    t = point(seg,u)
    cols = X(t)
    residual = det(cols[1:])
    if not residual.lo <= 0 <= residual.hi:
        raise Unresolved("Right cubic residual interval misses zero")
    r = vec([0]+[(-1)**k*det(np.delete(cols,k,axis=0)) for k in range(1,4)])
    p = _minors(A,W,t)
    g = M @ p
    # Q and P are used projectively. Scale each vector before squaring
    # to prevent a small but resolved component from underflowing.
    def scaled(v):
        size = max(max(abs(k.lo),abs(k.hi)) for k in v).bit_length()
        from balls import BITS
        a = v*q(1 << max(0,BITS-size))
        if dot(a,a).sign() <= 0:
            raise Unresolved("Lost projective vector")
        return a
    Q = source._quat_mul(scaled(r),vec([0,*scaled(g)]))/q(4)
    return h,unit(scaled(p)),Q,witness


def anchor():
    # Local times two Hermitian reflections. det(coefficient_matrix) = 2^-26.
    def reflect(v):
        x = mat([v]).T
        return eye(4) - (x @ dag(x))/2
    local = kron(I2,qmat(vec([1,-1,1,1])/q(2)))
    return local @ reflect([1,1,1,1]) @ reflect([1,1,1,-I])


def nearby_relatives(H,p):
    """A short SU(4) path to escape a vanishing coefficient determinant.
    At most 48 zeros of the numerator in exact arithmetic. Finite interval
    evaluation may still fail to decide a sign, so the caller can reject.
    """
    E = eye(4)
    base = dag(H) @ anchor()
    for phase in (c(1),-c(1),I,-I,c(q(3,5),q(4,5))):
        try:
            V = base*phase
            B = (V-E) @ inv(V+E)
            if sum(z.real**2+z.imag**2 for z in B.flat) < 256:
                break
        except ArithmeticError:
            pass
    else:
        raise Unresolved("Cayley chart not separated")
    for j in range(1,50):
        t = q(j,1 << (p+16))
        C = (E+B*t) @ inv(E-B*t)
        Y = (H @ C) * circle_sqrt(circle_sqrt(det(C))).conjugate()
        dist2 = sum(z.real**2+z.imag**2 for z in (Y-H).flat)
        if dist2.hi < q(1,1 << (2*p+10)).lo:
            yield j,Y


def right_axis(H,p,meta):
    try:
        data = direct_axis(H)
        meta['right_axis'] = 'direct_cubic'
        return H, data
    except ArithmeticError as exc:
        meta['direct_axis_exception'] = str(exc)
    for j,Y in nearby_relatives(H,p):
        try:
            data = direct_axis(Y)
            meta.update(right_axis='nearby_cubic',right_trial=j)
            return Y, data
        except ArithmeticError:
            continue
    raise Unresolved("No separated cubic and recoverable root")


def prepare_right(Q2,Q3,zV,p,meta):
    """Use the same outer conjugator and recovery identities as §9."""
    H,(h,pprime,quaternion,root) = right_axis(dag(Q2) @ Q3,p,meta)
    V = rot(kron(P[2],P[2]),zV)
    qprime,m,zv,zd,zu,w,v0,v1,Ed,Z0 = source._align(H,h,pprime,quaternion)
    state,info = source._outer(Q3,zV,V,m,w,v0,v1,Ed,Z0)
    wt = state["Wt"]
    obs = wt @ kron(axis(state["input_axis"]),I2) @ dag(wt)
    v = source._local_vector(obs)
    cols = [vec(tr(kron(s,t) @ obs).real/4 for s in P) for t in P]
    cv = max(cols,key=lambda col: dot(col,col))
    if dot(cv,cv).sign():
        d = unit(cv)
        corr = vec(dot(d,col) for col in cols)
        mR = unit(corr)
    else:
        mR = vec([0,0,1])
        d = source._perpendicular(v) if dot(v,v).sign() else mR
        corr = vec([0,0,0])
    state.update(m=m,pprime=pprime,qprime=qprime,zv=zv,zd=zd,zu=zu,d=d,
                 localv=v,corrw=corr,observable=obs)
    return dict(m_R=mR,Q2=Q3 @ dag(H),Q3=Q3,V=V,internal=state,
                witness=dict(root=root,**info),root_witness=root)
