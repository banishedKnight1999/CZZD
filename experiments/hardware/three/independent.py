"""Second route to the mean fidelity at p2=.005. No PTM or C++ required.

Propagate all matrix units in computational coordinates, apply the physical
noise as explicit Pauli mixtures and calibrate the reference error by bisection.
"""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import csv,json
from pathlib import Path
import numpy as np
import targets
ROOT=Path(__file__).resolve().parent
I=np.eye(2,dtype=complex)
faults=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
ops=[[np.kron(np.kron(q,I),I),np.kron(np.kron(I,q),I),np.kron(np.kron(I,I),q)] for q in faults]
Z=ops[2]
pair=[Z[0]@Z[1],Z[0]@Z[2],Z[1]@Z[2]]
units=np.eye(64,dtype=complex).reshape(64,8,8)

def calibrate(p2):
    lo,hi=0.,.1
    for _ in range(60):
        x=(lo+hi)/2
        tr=1+2*(1-4*x/3)*(1-2*x)+(1-4*x/3)
        if 1-(4+tr*tr)/20 < p2:lo=x
        else:hi=x
    return (lo+hi)/2

def apply(U,B):return U@B@U.conj().T

def direct(i,scheme,v):
    U=targets.target(i)
    with np.load(ROOT/'inputs'/scheme/f'{i}.npz') as src:
        K=src['local']
        theta=src['theta']
    # Each row of R is a computational matrix unit, evolved separately.
    R=np.concatenate((units,np.outer(v,v.conj())[None,:,:]))
    R=apply(K[0],R)
    lam=calibrate(.005)
    a=np.pi/4
    for j,t in enumerate(theta):
        x,y,z=abs((t+a)%(2*a)-a)/2
        M=np.array([[0,x,y],[x,0,z],[y,z,0]])
        N=sum(np.linalg.svd(M,compute_uv=False))
        for k,weight in enumerate(M.sum(axis=1)):
            if weight==0:continue
            q=N*weight/M.sum()
            s=q/(q+a*(1-lam)/(2*lam))
            R=(1-s)*R+s/3*sum(apply(p[k],R) for p in ops)
            R=(1-lam)*R+lam*apply(Z[k],R)
        D=np.eye(8)
        for angle,G in zip(t,pair):
            D=D@(np.cos(angle)*np.eye(8)+1j*np.sin(angle)*G)
        R=apply(K[j+1]@D,R)
    R=apply(U.conj().T,R)
    avg=(8+R[:64].reshape(64,64).trace())/72
    trial=v.conj()@R[-1]@v
    assert abs(avg.imag)<1.e-11 and abs(trial.imag)<1.e-11
    return avg.real, trial.real

def main():
    with (ROOT/'main.csv').open() as f:rows=list(csv.DictReader(f))
    V=np.load(ROOT/'witnesses.npy')
    assert len(rows)==len(V)==312
    results=[]
    for r,v in zip(rows,V):
        j=int(r['id'])
        assert abs(np.linalg.norm(v)-1)<1e-12
        avg,trial=direct(j,r['scheme'],v)
        results.append(dict(id=j,scheme=r['scheme'],avg=avg,witness=trial,
                            avg_abs_diff=abs(avg-float(r['avg'])),witness_abs_diff=abs(trial-float(r['hi']))))
    with (ROOT/'independent.csv').open('w',newline='') as f:
        out=csv.DictWriter(f,list(results[0]))
        out.writeheader()
        out.writerows(results)
    summary={k:max(r[k] for r in results) for k in ('avg_abs_diff','witness_abs_diff')}
    assert max(summary.values())<1.e-10
    (ROOT/'independent.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)

if __name__=='__main__':main()
