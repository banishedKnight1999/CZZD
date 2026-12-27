"""Independent matrix-unit replay of all neutral-atom circuits.
Use a toggling frame. A physical pi pulse interchanges the excited/ground
populations for nonunital damping. Durations are in units pi/(4J).
"""
import os
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import itertools,math,csv,sys,argparse
from pathlib import Path
from functools import reduce,lru_cache
from concurrent.futures import ProcessPoolExecutor
from scipy.optimize import brentq
D=Path(__file__).resolve().parent
ROOT=D.parent
sys.path.insert(0,str(ROOT))
from three.targets import target
from three.full_heis.exact_heis import complex128
A=np.pi/4
@lru_cache(None)
def gamma(p,k):
    # Solve directly for the average state infidelity of the two-atom test channel.
    ref=lambda g:1-(4+(1+2*math.exp(-(.5+k)*g)+math.exp(-g))**2)/20
    g=brentq(lambda rate:ref(rate)-p,0,1,xtol=1e-16)
    assert abs(ref(g)-p)<2e-15
    return g

@lru_cache(None)
def masks(n):
    d=2**n
    m=np.arange(d*d)
    r,c=divmod(m,d)
    b=(np.arange(d)[:,None] >> np.arange(n-1,-1,-1))&1
    zz={(i,j):(1-2*b[:,i])*(1-2*b[:,j]) for i,j in itertools.combinations(range(n),2)}
    blocks=[]
    for i in range(n):
        gg=m[(b[r,i]==0)&(b[c,i]==0)]
        ee=m[(b[r,i]==1)&(b[c,i]==1)]
        off=m[b[r,i]!=b[c,i]]
        assert np.all(gg+(1<<(n-1-i))*(d+1)==ee)
        blocks.append((gg,ee,off))
    return zz,blocks

def schedule(raw,n):
    zz,_=masks(n)
    edges=list(zz)
    # Lattice optimization via edge magnitudes, followed by evaluation of all
    # equivalent representatives close enough for the minimum.
    folded=raw-np.round(raw/(2*A))*2*A
    wires=sorted(set(itertools.chain.from_iterable(e for e,v in zip(edges,folded) if v!=0)))
    assert len(wires) in (2,3)
    ph=sum(ang*zz[e] for e,ang in zip(edges,raw))
    if len(wires)==2:
        pair=tuple(wires)
        x=folded[edges.index(pair)]
        times=[(abs(x)/A,None if x>0 else wires[0])]
        best=abs(x)/A
    else:
        ab=list(itertools.combinations(wires,2))
        t=[folded[edges.index(e)]/A for e in ab]
        u,v,w=sorted(map(abs,t))
        best=v+min(w+u,2-w-u) if math.prod(t)<0 else w+v-u
        for l in itertools.product((0,1,-1),repeat=3):
            x,y,z=[a+2*b for a,b in zip(t,l)]
            dots=(x+y+z,z-x-y,y-x-z,x-y-z)
            T=-min(dots)
            if T<=best+1e-13:break
        assert abs(T-best)<2e-13
        times=[((T+f)/4,r) for f,r in zip(dots,[None]+wires) if (T+f)/4>1e-13]
    assert 1<=len(times)<=3
    seg=[]
    for dt,xwire in times:
        ang=A*dt*sum(zz[e]*(-1 if xwire in e else 1) for e in itertools.combinations(wires,2))
        ph=ph-ang
        seg.append((dt,xwire,np.exp(1j*ang)))
    corr=np.exp(1j*ph)
    # Check that the correction really is a local product of Z powers, up to phase.
    rel=corr/corr[0]
    assert np.max(abs(rel**2-1))<5e-13
    for i in range(2**n):
        assert abs(rel[i]-math.prod(rel[1<<j] for j in range(n) if i&(1<<j)))<5e-13
    return set(wires),seg,corr

def prepare(path,n,tag,sch):
    with np.load(path) as z:
        if n==3:
            U=complex128() if tag==600 else target(tag)
            K=z['local']
        else:
            U=z['target']
            K=np.asarray([reduce(np.kron,layer) for layer in z['K']])
        th=z['theta']
        phase=z['phase'].item()
    last=set()
    steps=[]
    W=K[0].copy()
    nseg=changes=0
    total=exposure=0.
    for row,L in zip(th,K[1:]):
        active,seg,corr=schedule(row,n)
        moving=(active^last) if n==3 and sch in ('zxz','qsd') and last else set()
        last=active
        assert len(moving) in [0,2]
        changes+=int(bool(moving))
        for dt,wire,P in seg:
            total+=dt
            exposure+=len(active)*dt
            nseg+=1
            W=P[:,None]*W
        L=L*corr[None,:]
        W=L@W
        steps.append((moving,active,seg,L))
    ideal=float(np.linalg.norm(phase*W-U,2))
    assert ideal<3e-9,ideal
    return (n,K[0],steps,U),dict(ideal_op=ideal,echo=total,exposure=exposure,switches=changes,segments=nseg)

def evolve(program,p,k=.5,transport=0.,decay=True,dephase=True,reverse=False):
    n,K,steps,U=program
    d=2**n
    _,blocks=masks(n)
    g=gamma(p,k)
    g1=g if decay else 0.
    gphi=g*k if dephase else 0.
    # Row j carries the flattened output of matrix unit j.
    S=np.eye(d*d,dtype=complex).reshape(d*d,d,d)
    S=K@S@K.conj().T
    for moving,active,seg,L in steps:
        B=S.reshape(d*d,d*d)
        if transport:
            for i in moving:B[:,blocks[i][2]]*=1-2*transport
        for dt,X,phase in (reversed(seg) if reverse else seg):
            S*=phase[:,None]*phase.conj()[None,:]
            damping=math.exp(-dt*g1)
            coherence=math.exp(-dt*(.5*g1+gphi))
            for wire in active:
                gg,ee,off=blocks[wire]
                if X==wire:gg,ee=ee,gg
                if damping!=1.:
                    B[:,gg]+=(1-damping)*B[:,ee]
                    B[:,ee]*=damping
                B[:,off]*=coherence
        S=L@S@L.conj().T
    S=U.conj().T@S@U
    tr=S.trace(axis1=1,axis2=2).reshape(d,d)
    assert np.max(abs(tr-np.eye(d)))<5e-11
    R=S.reshape(d*d,d*d)
    f=(d+R.trace())/(d*(d+1))
    assert abs(f.imag)<5e-13 and f.real<=1+5e-12
    return float(f.real),R

def calibration():
    for n in (2,3,4):
        d=2**n
        I=np.eye(d)
        theta=np.zeros(n*(n-1)//2)
        theta[0]=A
        active,seg,C=schedule(theta,n)
        U=np.diag(seg[0][2]*C)
        prog=(n,I,[(set(),active,seg,np.diag(C))],U)
        for p,k in itertools.product((0.,.0002,.0008,.005,.01),(0.,.5,2.)):
            f,R=evolve(prog,p,k)
            assert abs(1-f-1.25*p*d/(d+1))<1e-13
    print('Reference calibration checks passed, d=4, 8, 16.',flush=True)

def run_one(args):
    n,path=args
    if n==4:
        tag,scheme=path.stem.split('_')
        tag=int(tag)
    else:
        tag=int(path.stem)
        scheme=path.parent.name
    program,stat=prepare(path,n,tag,scheme)
    out=[]
    for p in ((.005,) if n==3 else (.0008,.005)):
        avg,R=evolve(program,p)
        rec=dict(id=tag,scheme=scheme,p2=p,avg=avg,**stat)
        if n==3:
            rec['avg_k0']=evolve(program,p,0.)[0]
            rec['avg_k2']=evolve(program,p,2.)[0]
            rec['avg_relax']=evolve(program,p,dephase=False)[0]
            rec['avg_dephase']=evolve(program,p,decay=False)[0]
            for rate,field in [(1e-4,'avg_shuttle'),(5e-4,'avg_move5'),(1e-3,'avg_move10')]:
                rec[field]=evolve(program,p,transport=rate)[0] if scheme!='qis' else avg
            rec['avg_reversed']=evolve(program,p,reverse=True)[0] if scheme=='qis' else avg
            # Store the full row-vectorized channel to check upper witnesses later.
            np.save(D/'maps'/f'{tag}_{scheme}.npy',R)
        else:
            rec['avg_reversed']=evolve(program,p,reverse=True)[0] if scheme=='czzd48' and p==.005 else avg
        out.append(rec)
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    par=argparse.ArgumentParser()
    par.add_argument('--n',type=int,choices=(3,),default=3)
    par.add_argument('--jobs',type=int,default=2)
    args=par.parse_args()
    n=args.n
    calibration()
    if n==3:
        files=sorted((ROOT/'three/inputs').glob('*/*.npz'))+sorted((ROOT/'three/full_heis/inputs').glob('*/*.npz'))
        (D/'maps').mkdir(exist_ok=True)
        assert len(files)==315
    out=[]
    with ProcessPoolExecutor(args.jobs) as pool:
        for j,result in enumerate(pool.map(run_one,[(n,f) for f in files])):
            if j%10==0:print(j,files[j].name,result[0]['avg'],flush=True)
            out.extend(result)
    with (D/f'replay{n}.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=out[0])
        w.writeheader()
        w.writerows(out)
    print('Verified',len(out))
