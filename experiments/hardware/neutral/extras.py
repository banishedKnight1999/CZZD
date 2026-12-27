"""Optional control and routing costs and a change of exposure schedule.
Use exact channel sums through the full 64-dimensional computational basis.
The three-atom variant holds the isolated reference *rates* fixed; its effective
embedded serial gate has higher loss and is not recalibrated to the two-atom p2.
"""
from replay import *
D2=np.eye(2)
X=np.array([[0.,1.],[1.,0.]])
Z=np.diag([1.,-1.])
Y=1j*X@Z
def kron(a):return reduce(np.kron,a)
def conj(A):return np.kron(A,A.conj())
def lift(k,M):
    return kron([M if i==k else D2 for i in range(3)])
I64=np.eye(64)
XG=[lift(i,X) for i in range(3)]
ZG=[lift(i,Z) for i in range(3)]
ALL=np.diag(ZG[0]@ZG[1]+ZG[0]@ZG[2]+ZG[1]@ZG[2])
perm=np.arange(64).reshape([2]*6).transpose(0,3,1,4,2,5).reshape(-1)
inv=np.argsort(perm)
def channel_on_wires(matrices):
    return kron(matrices)[inv][:,inv]
def local_support(K):
    # A tensor factor is a scalar iff it commutes with both generators.
    dx=[max(abs(G@K-K@G).max() for G in pair) for pair in zip(XG,ZG)]
    assert not any(1e-11<x<1e-9 for x in dx),dx
    return tuple(i for i,x in enumerate(dx) if x>1e-10)
@lru_cache(None)
def local_error(sites,r):
    # Depolarizing channel of one-qubit average infidelity r.
    ch=(1-1.5*r)*np.eye(4)+.5*r*(conj(X)+conj(Y)+conj(Z))
    assert abs(1-(2+ch.trace())/6-r)<2e-15
    return channel_on_wires([ch if i in sites else np.eye(4) for i in range(3)])
@lru_cache(None)
def damp(t,k):
    g=gamma(.005,k)
    d=np.exp(-t*g)
    p=.5*(1-np.exp(-t*g*k))
    a=np.diag([1,np.sqrt(d)])
    b=np.array([[0,np.sqrt(1-d)],[0,0]])
    return ((1-p)*np.eye(4)+p*conj(Z))@(conj(a)+conj(b))
def variant(program,zone=False):
    n,K,steps,U=program
    assert n==3
    r=.06*.005
    sites=local_support(K)
    S=conj(K)
    T=local_error(sites,r)@S
    # flags: no optional controls, control errors, controls plus routing.
    R=np.stack([S,T,T])
    cnt=len(sites)
    xc=0
    exposure=0.
    for moving,active,seg,L in steps:
        if not zone:
            for i in moving:R[2]=.9999*R[2]+.0001*conj(ZG[i])@R[2]
        if zone and len(active)==2:
            # Constant three-atom zone. Positive edge: +++ and inversion
            # of the spectator. Negative edge: invert each endpoint in turn.
            t,w,_=seg[0]
            assert len(seg)==1
            spectator=next(iter({0,1,2}-active))
            flips=[None,spectator] if w is None else sorted(active)
            new=[]
            for flip in flips:
                J=XG[flip] if flip is not None else np.eye(8)
                new.append((t/2,flip,np.diag(J@np.diag(np.exp(1j*t*A*ALL/2))@J)))
            assert np.max(abs(new[0][2]*new[1][2]-seg[0][2]))<1e-12
            seg=new
            active={0,1,2}
        for t,w,diag in seg:
            exposure+=len(active)*t
            J=XG[w] if w is not None else np.eye(8)
            # Physical presentation X -> positive native evolution -> noise -> X.
            V=J@np.diag(diag)
            if w is not None:
                R=conj(J)@R
                R[1:]=local_error((w,),r)@R[1:]
            F=channel_on_wires([damp(t,.5) if i in active else np.eye(4) for i in range(3)])
            R=(F@conj(V@J.T))@R
            if w is not None:
                R=conj(J)@R
                R[1:]=local_error((w,),r)@R[1:]
                xc+=2
        R=conj(L)@R
        sites=local_support(L)
        cnt+=len(sites)
        R[1:]=local_error(sites,r)@R[1:]
    R=conj(U.conj().T)@R
    assert abs(R[:,::9,:].sum(axis=1)-np.eye(8).reshape(64)).max()<5e-11
    f=(8+R.trace(axis1=1,axis2=2).real)/72
    for m in R[1:]:
        C=m.reshape(8,8,8,8).transpose(0,2,1,3).reshape(64,64)
        assert np.linalg.eigvalsh(C)[0]>-1.e-10
    return dict(avg=f[0],avg_local=f[1],avg_local_move=f[2],single=cnt,xpulses=xc,exposure=exposure)
def process(row):
    i=int(row['id'])
    sch=row['scheme']
    sub='three/inputs' if i!=600 else 'three/full_heis/inputs'
    prog,_=prepare(ROOT/sub/sch/f'{i}.npz',3,i,sch)
    v=variant(prog)
    w=variant(prog,True)
    assert abs(v['avg']-float(row['avg']))<1.e-11
    return dict(id=i,scheme=sch,**v,zone_avg=w['avg'],zone_local=w['avg_local'],zone_xpulses=w['xpulses'],zone_exposure=w['exposure'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    records=list(csv.DictReader((D/'three/main.csv').open()))
    with ProcessPoolExecutor(2) as pool:results=list(pool.map(process,records,chunksize=4))
    with (D/'extras.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=results[0])
        w.writeheader()
        w.writerows(results)
    for sch in ('qis','zxz','qsd'):
        print(sch,{k:float(np.median([r[k] for r in results if r['scheme']==sch and int(r['id'])<100])) for k in list(results[0])[2:]})
