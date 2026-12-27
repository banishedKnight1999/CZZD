"""Cross-check three-qubit ion channels against the Pauli-transfer simulation."""
import os
for key in ["OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"]:
    os.environ[key]="1"
import argparse, csv, itertools, math, sys
from functools import reduce, lru_cache
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
A=np.pi/4
sigmas=np.array([[[1,0],[0,1]],[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
tensor=lambda mats:reduce(np.kron,mats)

@lru_cache(None)
def signs(n):
    wires=np.array(list(itertools.product([1,-1],repeat=n)))
    edges=np.array(list(itertools.combinations(range(n),2)))
    return wires[:,edges[:,0]]*wires[:,edges[:,1]], edges.T

def calibrate(p):
    # Solve 1-2 lambda + 4 lambda^2/3 = sqrt(1 - 5p/4)
    e=1.25*p/(1+math.sqrt(1-1.25*p))
    lam=e/(1+math.sqrt(1-4*e/3))
    assert abs(.8*(1-(1-2*lam+4*lam**2/3)**2)-p)<1.e-14
    return lam

def load_plan(path,n):
    with np.load(path,allow_pickle=False) as r:
        theta=r['theta']
        if n==3:
            from three.targets import target
            K=r['local']
            U=target(int(path.stem))
        else:
            K=np.stack([tensor(m) for m in r['K']])
            U=r['target']
        phase=r['phase'].item()
    return U,theta,K,phase

def plan(U,theta,K,phase):
    d=len(U)
    n=d.bit_length()-1
    pair,(i,j)=signs(n)
    assert U.shape==(d,d) and theta.shape==(len(K)-1,len(i))
    assert np.max(abs(U@U.conj().T-np.eye(d)))<1.e-10
    assert np.max(abs(K@K.conj().transpose(0,2,1)-np.eye(d)))<1.e-10
    steps=np.array(K,dtype=complex,copy=True)
    steps[1:]*=np.exp(1j*theta@pair.T)[:,None,:]
    W=phase*reduce(np.matmul,steps[::-1])
    err=float(np.linalg.norm(W-U,2))
    if err>1e-7: raise ValueError(('wrong ideal circuit',err))
    steps[-1]=phase*U.conj().T@steps[-1]
    # Keep full original angles in the unitaries. Folding into the following
    # locals leaves their product with the preceding diagonal unchanged.
    angles=np.abs(theta-2*A*np.rint(theta/(2*A)))
    M=np.zeros((len(theta),n,n))
    M[:,i,j]=M[:,j,i]=angles/2
    inc=M.sum(axis=1)
    assert ((inc>0).sum(axis=1)<=3).all(), "gate uses more than three wires"
    nuc=np.linalg.svd(M,compute_uv=False).sum(axis=1)
    q=inc*(nuc/np.where(inc.sum(axis=1)==0,1,inc.sum(axis=1)))[:,None]
    # Min total positive echo time in units a/J. This is separate from ion noise.
    echo=0.
    for t,f in zip(theta,angles):
        active=f>0
        vals=sorted(list(f[active])+[0.]*(3-int(active.sum())))
        u,v,w=vals
        sign=np.prod((t-2*A*np.rint(t/(2*A)))[active])
        echo+=(w+v-u if sign>=0 else v+min(w+u,2*A-w-u))/A
    return steps,q,dict(layers=len(theta),ideal_op=err,angle=float(angles.sum()/A),
                        drive=float(nuc.sum()/(2*A)),echo=float(echo),active=int((q>0).sum()))

@lru_cache(None)
def indices(n):
    # Each row of an E_ij image is located by a pair of output bit strings.
    d=1<<n
    r,c=np.divmod(np.arange(d*d),d)
    result=[]
    for bit in (2**k for k in reversed(range(n))):
        same=np.flatnonzero(((r^c)&bit)==0)
        flip=((r[same]^bit)*d)+(c[same]^bit)
        diff=np.flatnonzero(((r^c)&bit)!=0)
        result.append((same,flip,diff))
    return result

def rates(q,p):
    z=calibrate(p)
    scat=2*z*q/(2*z*q+A*(1-z))
    phase=z*(q>0)
    pI=np.prod((1-scat)*(1-phase)+scat*phase/3)
    return scat,phase,pI

def evaluate(steps,q,stats,p):
    """Trace the superoperator by propagating all d^2 matrix units in a batch."""
    d=len(steps[0])
    n=d.bit_length()-1
    scatter,z,pI=rates(q,p)
    S=np.eye(d*d,dtype=complex).reshape(-1,d,d)
    S=steps[0]@S@steps[0].conj().T
    for L,s,ph in zip(steps[1:],scatter,z):
        B=S.reshape(d*d,d*d)
        for alpha,beta,(same,flip,diff) in zip(s,ph,indices(n)):
            if alpha==beta==0: continue
            # Diagonal blocks mix with probability 2s/3. Off-diagonal blocks
            # acquire the factors of the isotropic and phase-flip channels.
            B[:,same]=(1-2*alpha/3)*B[:,same]+(2*alpha/3)*B[:,flip]
            B[:,diff]*=(1-4*alpha/3)*(1-2*beta)
        S=L@B.reshape(-1,d,d)@L.conj().T
    avg0=np.trace(S.reshape(d*d,d*d))/(d*d)
    assert abs(avg0.imag)<2e-10
    tp=np.max(abs(S.trace(axis1=1,axis2=2).reshape(d,d)-np.eye(d)))
    unital=np.max(abs(S[::d+1].sum(axis=0)-np.eye(d)))
    assert max(tp,unital)<2.e-10
    Fe=float(avg0.real)
    avg=(1+d*Fe)/(d+1)
    lower=(1+d*pI*(1-stats['ideal_op']**2/2)**2)/(d+1)
    assert lower<=avg+2e-10 and avg<=1+2e-10
    return dict(avg=avg,process=Fe,p_identity=pI,identity_floor=lower,tp_defect=float(tp),
                unital_defect=float(unital)),S

def direct_test(steps,q,p,S):
    """Independent check using literal Kraus mixtures on three pure inputs."""
    rng=np.random.default_rng(32535)
    d=len(steps[0])
    n=d.bit_length()-1
    full=[[tensor([sigmas[op if k==wire else 0] for k in range(n)]) for op in (1,2,3)] for wire in range(n)]
    s,z,_=rates(q,p)
    vs=rng.normal(size=(3,d))+1j*rng.normal(size=(3,d))
    vs/=np.linalg.norm(vs,axis=1,keepdims=True)
    test=np.einsum('bi,bj->bij',vs,vs.conj())
    B=steps[0]@test@steps[0].conj().T
    for L,ss,zz in zip(steps[1:],s,z):
        for a,b,ops in zip(ss,zz,full):
            if a==b==0: continue
            B=(1-a)*B+(a/3)*sum(P@B@P for P in ops)
            B=(1-b)*B+b*ops[-1]@B@ops[-1]
        B=L@B@L.conj().T
    delta=np.max(abs(B-(test.reshape(3,-1)@S.reshape(d*d,d*d)).reshape(3,d,d)))
    assert delta<1.e-11,delta
    return float(delta)

def single_gate():
    for p in [.0002,.0008,.005,.01]:
        for n in [2,3,4]:
            signs0,pairs=signs(n)
            theta=np.zeros((1,len(pairs[0])))
            theta[0,0]=A
            U=np.diag(np.exp(1j*(signs0@theta[0])))
            L=np.array([np.eye(2**n)]*2)
            ops,q,stats=plan(U,theta,L,1.)
            r,_=evaluate(ops,q,stats,p)
            assert abs(1-r['process']-5*p/4)<3e-14
            assert abs(1-r['avg']-2**n/(1+2**n)*5*p/4)<3e-14
    print("Single reference verified on d=4,8,16 for four p2 values.")

def rerun(n):
    if n==3:
        files=sorted((ROOT/'three'/'inputs').glob('*/*.npz'))
        assert len(files)==312,len(files)
        ref={(r['scheme'],int(r['id'])):float(r['avg']) for r in csv.DictReader((ROOT/'three/main.csv').open())}
        assert len(ref)==312
    rows=[]
    for path in files:
        if n==3:
            idx=int(path.stem)
            key=path.parent.name
        else:
            tag,key=path.stem.split('_',1)
            idx=int(tag)
        ops,q,stats=plan(*load_plan(path,n))
        for p in ([.005] if n==3 else [.0008,.005]):
            value,S=evaluate(ops,q,stats,p)
            if key in ['zxz','zxz95','qsd']:
                assert abs(value['p_identity']-(1-5*p/4)**stats['layers'])<1e-12
            delta=direct_test(ops,q,p,S)
            row=dict(id=idx,scheme=key,p2=p,**stats,**value,kraus_max_abs=delta)
            if n==3:
                row['ptm_abs_diff']=abs(value['avg']-ref[key,idx])
                assert row['ptm_abs_diff']<1e-10
            rows.append(row)
        if n==4: print(path.name,stats['layers'],stats['ideal_op'],value['avg'],flush=True)
    csvpath=ROOT/('three_crosscheck.csv' if n==3 else 'four_results.csv')
    with csvpath.open('w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
    print(csvpath.name,len(rows),'Kraus residual',max(x['kraus_max_abs'] for x in rows))
    if n==3:print('Max PTM difference',max(x['ptm_abs_diff'] for x in rows))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    parser=argparse.ArgumentParser()
    parser.add_argument('--n',type=int,choices=[3], default=3)
    args=parser.parse_args()
    single_gate()
    if args.n: rerun(args.n)
