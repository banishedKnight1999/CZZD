"""Independent Pauli-transfer replay of the optional controls and exposure runs.

From neutral/three, run python3 -B check_extras.py after building ../../three/ray.so.
This script reads the archived pulse matrices. It opens ../extras.csv only after
propagating all circuits, and saves check_extras.csv and check_extras.json.
"""
import csv, json, hashlib
import run_neutral as base
import numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
P2=.005
R=.06*P2
ALPHA=1-2*R
assert abs(1-(3+3*ALPHA)/6-R)<1e-14
# kappa = 1/2 gives c(t) = d(t). The fixed two-atom calibration gives
# d(t0) = [sqrt(16-20p2)-1]/3. This also applies to all three-atom zones.
D=(np.sqrt(16-20*P2)-1)/3
assert abs(-np.log(D)-base.G0)<1e-14
IDENTITY=np.eye(64)
FPS=('avg','avg_local','avg_local_move','zone_avg','zone_local')
COUNTS=('single','xpulses','zone_xpulses')
TIMES=('exposure','zone_exposure')

def local_sites(K):
    # A local tensor factor is scalar iff it commutes with both X and Z.
    out=[]
    for q in range(3):
        g=base.WIRES[q,[1,3]]
        err=np.linalg.norm((K@g-g@K).ravel())
        assert err<1.e-11 or err>1.e-9
        if err>1.e-9:out.append(q)
    return out

def pulse(S,q):
    if q<0:return
    S*=base.XPTM[q][None,:,None]
    S[1:,base.WORDS[:,q]!=0]*=ALPHA

def local(S,K):
    sites=local_sites(K)
    S=base.ideal(K)@S
    for q in sites:S[1:,base.WORDS[:,q]!=0]*=ALPHA
    return S,len(sites)

def segment(S,flip,dt,active):
    pulse(S,flip)
    strength=np.array([int(u in active and v in active) for u,v in base.EDGES])
    V=np.diag(np.exp(1j*base.A*dt*(base.IMG@strength)))
    S=base.ideal(V)@S
    d=D**dt
    for q in active:
        S[:,base.WORDS[:,q]!=0]*=d
        S[:,base.ZROW[q]]+=(1-d)*S[:,base.IROW[q]]
    pulse(S,flip)
    return S,base.XMAT[flip]@V@base.XMAT[flip]

def run_schedule(U,scheme,angles,L,all_three):
    # Batch zero control error, controls only, controls plus pair switches.
    S,n=local(np.tile(IDENTITY,(3,1,1)),L[0])
    previous=()
    flips=0
    exposure=0.
    for layer,t in enumerate(angles):
        active,seq,shift=base.schedule(t)
        if all_three and len(active)==2:
            spectator=3-sum(active)
            q0,q1=active if seq[0][0]>=0 else (-1,spectator)
            tau=seq[0][1]/2
            seq=[(q0,tau),(q1,tau)]
            active=(0,1,2)
        if previous and previous!=active and scheme!='qis' and not all_three:
            for q in set(previous)^set(active):
                S[2,base.XY[q]]*=1-2*base.SWITCH
        previous=active
        W=base.I8
        for q,dt in seq:
            S,V=segment(S,q,dt,active)
            W=V@W
            flips+=2*int(q>=0)
            exposure+=len(active)*dt
        comp=np.exp(-2j*base.A*(base.IMG@shift))
        assert np.max(abs(comp[:,None]*W-np.diag(np.exp(1j*base.IMG@t))))<1e-12
        S,num=local(S,L[layer+1]*comp[None,:])
        n+=num
    S=base.ideal(U.conj().T)@S
    assert np.max(abs(S[:,0]-IDENTITY[0]))<1e-11
    F=(8+S.trace(axis1=1,axis2=2))/72
    assert F[2]<=F[1]+1e-12<F[0]
    return F,n,flips,exposure

def run_one(i,scheme):
    src=base.SRC if i!=base.FULL else base.SRC/'full_heis'
    U=base.targets.target(i) if i!=base.FULL else base.complex128()
    with np.load(src/'inputs'/scheme/f'{i}.npz') as f:
        t,L=base.fold(f['theta'],f['local'])
    v,n,x,e=run_schedule(U,scheme,t,L,False)
    w,m,y,f=run_schedule(U,scheme,t,L,True)
    assert n==m and abs(w[2]-w[1])<1.e-12
    return dict(id=i,scheme=scheme,avg=v[0],avg_local=v[1],avg_local_move=v[2],single=n,xpulses=x,
                exposure=e,zone_avg=w[0],zone_local=w[1],zone_xpulses=y,zone_exposure=f)

def main():
    data=[run_one(i,scheme) for i in (*base.IDS,base.FULL) for scheme in base.SCHEMES]
    src=base.HERE.parent/'extras.csv'
    with src.open() as f:rows=list(csv.DictReader(f))
    lookup={(int(r['id']),r['scheme']):r for r in rows}
    assert len(rows)==len(lookup)==len(data)==315
    keys=FPS+COUNTS+TIMES
    for row in data:
        r=lookup[row['id'],row['scheme']]
        for k in keys:row[k+'_abs_diff']=abs(row[k]-float(r[k]))
    base.write('check_extras.csv',data)
    diff={k:float(max(row[k+'_abs_diff'] for row in data)) for k in keys}
    config=dict(n_circuits=len(data),p2=P2,kappa=.5,r=R,shuttle_error=base.SWITCH,
                reference_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),max_abs_diff=diff)
    print(config)
    (base.HERE/'check_extras.json').write_text(json.dumps(config,indent=2)+'\n')
    assert all(diff[k]==0 for k in COUNTS) and max(diff.values())<1e-11

if __name__=='__main__':main()
