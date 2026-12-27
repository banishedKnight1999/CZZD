"""Three-qubit trapped-ion simulation for Appendix C.3.

Read only the pulse sequences and regenerate each target. No archived noisy
scores or channel arrays enter this experiment. Compile ray.cpp with build.sh.
"""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from itertools import product
import json, argparse, platform, sys, time
import numpy as np
import mpmath
import targets, ppt, witness

HERE=Path(__file__).resolve().parent
IDS=(*range(100),500,501,502,503)
SCHEMES=('qis','zxz','qsd')
P2=np.array([0,2,5,8,10,15,20,25,30,35,40,45,50,55,60,65,70,75,80,85,90,95,100])/1e4
DELTA=1-np.sqrt(1-1.25*P2)
RATES=DELTA/(1+np.sqrt(1-4*DELTA/3))
REF=int(np.flatnonzero(P2==.005)[0])
A=np.pi/4
I8=np.eye(8)
I64=np.eye(64)
EDGES=((0,1),(0,2),(1,2))
WORDS=np.array(list(product(range(4),repeat=3)))
P=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])],complex)
def word(w): return np.kron(np.kron(P[w[0]],P[w[1]]),P[w[2]])
BASIS=np.array([word(w).flatten(order='F') for w in WORDS]).T/np.sqrt(8)
BD=BASIS.conj().T.copy()
WIRES=np.array([[word([i if q==j else 0 for q in range(3)]) for i in range(4)] for j in range(3)])
ZZ=np.array([WIRES[x,3]@WIRES[y,3] for x,y in EDGES])
IMG=np.diagonal(ZZ,axis1=1,axis2=2).T.real
ECHO=np.array([[1,1,1],[-1,-1,1],[-1,1,-1],[1,-1,-1]],float)
SHIFT=np.array(list(product([0,1,-1],repeat=3)))
def ideal(U):
    T=BD@np.kron(U.conj(),U)@BASIS
    assert np.max(abs(T.imag))<1e-11
    return T.real.copy()
def opnorm(A): return float(np.linalg.norm(A,2))
def fold(th,L):
    k=np.rint(th/(2*A)).astype(int)
    t=th-2*A*k
    assert abs(t).max()<=A+1e-13
    K=L.copy()
    K[1:]*=((1j)**((k@IMG.T).astype(int)%4))[:,None,:]
    return t,K
def circuit(t,L,ph):
    W=L[0]
    for j,v in enumerate(t): W=L[j+1]@(np.exp(1j*IMG@v)[:,None]*W)
    return ph*W
def rates(t):
    M=np.zeros((len(t),3,3))
    for j,(x,y) in enumerate(EDGES):
        M[:,x,y]=M[:,y,x]=abs(t[:,j])/2
    N=abs(np.linalg.eigvalsh(M)).sum(axis=1)
    w=M.sum(axis=2)
    denom=w.sum(axis=1,keepdims=True)
    q=N[:,None]*w/np.where(denom>0,denom,1)
    r=RATES[:,None,None]
    s=2*r*q/(2*r*q+A*(1-r))
    z=r*(w>0)
    return N,s,z

def evolve(t,L,U,s,z):
    # Columns propagate all 64 normalized Pauli basis elements.
    S=np.broadcast_to(ideal(L[0]),(len(P2),64,64)).copy()
    for j,v in enumerate(t):
        f=(1-4*s[:,j,None,:]/3*(WORDS!=0)).prod(axis=-1)
        g=(1-2*z[:,j,None,:]*((WORDS==1)|(WORDS==2))).prod(axis=-1)
        S*=(f*g)[:,:,None]
        S=ideal(L[j+1]*np.exp(1j*IMG@v)[None,:])@S
    S=ideal(U.conj().T)@S
    assert np.max(abs(S[:,0,:]-I64[0]))<1e-10
    assert np.max(abs(S[:,:,0]-I64[0]))<1e-10
    return S

def replay(U,theta,L,psi,r):
    # Independent direct density-matrix path, SVD and unfolded gates.
    rho=np.outer(psi,psi.conj())
    rho=L[0]@rho@L[0].conj().T
    for j,v in enumerate(theta):
        t=v-2*A*np.round(v/(2*A))
        M=np.zeros((3,3))
        for d,(x,y) in zip(t,EDGES): M[x,y]=M[y,x]=abs(d)/A
        drive=np.linalg.svd(M,compute_uv=False).sum()
        for q,Q in enumerate(WIRES):
            if M[q].sum()==0: continue
            a=drive*M[q].sum()/M.sum()
            p=a*r/(1+r*(a-1))
            rho=(1-p)*rho+(p/3)*sum(W@rho@W.conj().T for W in Q[1:])
            rho=(1-r)*rho+r*Q[3]@rho@Q[3]
        for Z,angle in zip(ZZ,v):
            B=np.cos(angle)*I8+1j*np.sin(angle)*Z
            rho=B@rho@B.conj().T
        rho=L[j+1]@rho@L[j+1].conj().T
    return U.conj().T@rho@U

def check_local(L):
    # Locality by ranks across every single-wire bipartition in operator space.
    a=L.reshape(-1,2,2,2,2,2,2).transpose(0,1,4,2,5,3,6).reshape(-1,4,4,4)
    for j in range(1,4):
        sv=np.linalg.svd(np.moveaxis(a,j,1).reshape(-1,4,16),compute_uv=False)
        assert sv[:,1].max()<1e-10
    assert np.max(abs(L@L.conj().transpose(0,2,1)-I8))<1e-10

def check_calibration():
    _,s,z=rates(np.array([[A,0.,0.]]))
    assert np.max(abs(s-z))<1.e-14
    tr1=1+2*(1-4*RATES/3)*(1-2*RATES)+(1-4*RATES/3)
    id1=(1-RATES)**2+RATES**2/3
    err=float(max(abs(1-(4+tr1**2)/20-P2).max(),abs(.8*(1-id1**2)-P2).max()))
    assert err<1e-13
    return err

def worst(T,S,ident,idx):
    info,x=witness.pure(T,n=12,seed=61393+5*idx,its=180)
    hi=float(info['witness'])
    a=S[1:,1:]
    lo=max(ident,float(info['spectral']),float((1+7*np.linalg.eigvalsh((a+a.T)/2)[0])/8))
    n=0
    for niter in [256,1024]:
        if hi-lo<(1.e-6 if niter==256 else 1.e-4): break
        new,D=ppt.solve(T,hi,it=niter)
        ppt.check(T,D,x)
        lo=max(lo,float(new))
        n=niter
    assert lo<=hi+1e-9
    return min(lo,hi),hi,n,x

def circuit_scores(i):
    U=targets.target(i)
    label=targets.name(i) if i!=503 else 'Trotter'
    assert opnorm(U@U.conj().T-I8)<1.e-12 and abs(np.linalg.det(U)-1)<1.e-12
    rows=[]; main=[]; witnesses=[]
    for scheme in SCHEMES:
        path=HERE/'inputs'/scheme/f'{i}.npz'
        with np.load(path) as data:
            raw,L0,phase=data['theta'],data['local'],complex(data['phase'].item())
        check_local(L0)
        d=len(raw)
        assert abs(abs(phase)-1)<1e-10 and L0.shape==(d+1,8,8)
        if scheme=='qis':assert d==8
        else:
            assert np.all((abs(raw)>1e-13).sum(axis=1)==1)
            assert np.max(abs(abs(raw).sum(axis=1)-A))<1e-12
            if i<500:assert d==(20 if scheme=='qsd' else 19)
        t,L=fold(raw,L0)
        W=circuit(t,L,phase)
        fold_err=opnorm(W-circuit(raw,L0,phase))
        ideal_err=opnorm(W-U)
        assert ideal_err<(.294*2**-27 if scheme=='qis' else 1e-10)
        assert fold_err<1e-11
        N,s,z=rates(t)
        if scheme!='qis':
            assert abs(s-z).max()<1e-14 and abs(N/A-1).max()<1e-12
        S=evolve(t,L,U,s,z)
        zero_ptm_err=float(np.max(abs(S[0]-ideal(U.conj().T@W))))
        assert zero_ptm_err<1e-10
        proc=S.trace(axis1=1,axis2=2)/64
        av=(8*proc+1)/9
        assert abs(av[0]-1)<1e-10 and (np.diff(av)<0).all()
        # Includes phase flips canceled by a Z-scattering event on the same ion.
        path_prob=np.prod((1-s)*(1-z)+s*z/3,axis=(1,2))
        if scheme!='qis':assert abs(path_prob-(1-1.25*P2)**d).max()<1e-12
        ent_lower=path_prob*abs(np.trace(U.conj().T@W)/8)**2
        av_lower=(8*ent_lower+1)/9
        assert np.all(av>=av_lower-1e-11)
        T=BASIS@S[REF]@BD
        J=T.reshape(8,8,8,8).transpose(0,2,1,3).reshape(64,64)
        assert np.max(abs(J-J.conj().T))<1e-10
        assert np.max(abs(J.reshape(8,8,8,8).trace(axis1=0,axis2=2)-I8))<1e-10
        choi_min=float(np.linalg.eigvalsh(J)[0])
        assert choi_min>=-1e-10
        lo,hi,n,x=worst(T,S[REF],float(path_prob[REF]*(1-ideal_err**2/2)**2),i)
        assert hi<=av[REF]+1e-9
        rng=np.random.default_rng([5751,i])
        y=rng.standard_normal((8,2)).view(complex).ravel()
        y=y/np.linalg.norm(y)
        replay_err=0.
        for psi in [x,y]:
            direct=replay(U,raw,L0,psi,RATES[REF])
            via=(T@np.kron(psi.conj(),psi)).reshape(8,8,order='F')
            replay_err=max(replay_err,float(np.max(abs(direct-via))))
            if psi is x: assert abs(psi.conj()@direct@psi-hi)<1.e-10
        assert replay_err<1e-10
        echo0=(-(t/A@ECHO.T).min(axis=1)).sum()
        echo=(-(t[:,None,:]/A+2*SHIFT[None,:,:])@ECHO.T).max(axis=2).min(axis=1).sum()
        assert echo<=echo0+1.e-11
        for j,r in enumerate(RATES):
            row=dict(id=i,target=label,scheme=scheme,p2=P2[j],lambda_ion=r,avg=av[j],process=proc[j],identity=path_prob[j],avg_lower=av_lower[j])
            rows.append(row)
            if j==REF:
                main.append(dict(**row,lo=lo,hi=hi,gap=hi-lo,layers=d,angle=abs(t).sum()/A,drive=N.sum()/(2*A),
                                 echo_folded=echo0,echo=echo,active_ions=int(np.count_nonzero(z[REF])),
                                 ppt_iters=n,ideal_op_err=ideal_err,fold_op_err=fold_err,zero_ptm_err=zero_ptm_err,
                                 replay_err=replay_err,choi_min=choi_min))
        witnesses.append(x)
    return main,rows,witnesses

def write(path,rows):
    with (HERE/path).open('w',newline='') as f:
        out=csv.DictWriter(f,list(rows[0]))
        out.writeheader()
        out.writerows(rows)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--jobs',type=int,default=2,choices=(1,2))
    parser.add_argument('--smoke',action='store_true')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError('Enable Python assertions')
    calib=check_calibration()
    start=time.monotonic()
    main_rows=[]; grid=[]; witnesses=[]
    if args.smoke:
        for i in [0,500,501,502,503]:
            scores = circuit_scores(i)[0]
            assert {r['scheme'] for r in scores} == set(SCHEMES)
            for row in scores:
                assert 0 < row['avg'] <= 1
                print(row['id'],row['scheme'],row['avg'],row['lo'],row['gap'],row['ppt_iters'],row['ideal_op_err'],flush=True)
        print('Time',time.monotonic()-start)
        return
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for n,(m,g,w) in enumerate(pool.map(circuit_scores,IDS),1):
            main_rows.extend(m)
            grid.extend(g)
            witnesses.extend(w)
            if n==1 or n%10==0 or n==len(IDS):
                print(n,'targets completed in',round(time.monotonic()-start,2),'s',flush=True)
    assert len(main_rows)==3*len(IDS) and len(grid)==len(main_rows)*len(P2)
    write('main.csv',main_rows)
    write('grid.csv',grid)
    np.save(HERE/'witnesses.npy',np.asarray(witnesses))
    meta=dict(python=sys.version,platform=platform.platform(),numpy=np.__version__,mpmath=mpmath.__version__,
              targets=list(IDS),schemes=list(SCHEMES),p2_grid=P2.tolist(),p2_worst=P2[REF],n_circuits=len(main_rows),
              n_grid_circuits=len(grid),calibration_err=calib,
              max_values={k:float(max(row[k] for row in main_rows)) for k in ('ideal_op_err','fold_op_err','zero_ptm_err','replay_err','gap')},
              min_choi=float(min(row['choi_min'] for row in main_rows)),
              min_nonzero_noise_margin=float(min(row['avg']-row['avg_lower'] for row in grid if row['p2']>0)))
    (HERE/'checks.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(json.dumps(meta['max_values']))

if __name__=='__main__':main()
