"""Four-qubit independent Pauli propagation with ZZ rotations and a scalar calibration solve."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
from itertools import product,combinations
from functools import reduce
import numpy as np
from pathlib import Path
import csv
HERE=Path(__file__).resolve().parent
A=np.pi/4
PAULIS=np.array([np.eye(2),[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])],complex)
def tensor(ops):return reduce(np.kron,ops)
labels=np.array(list(product(range(4),repeat=4)))
basis=np.stack([tensor(PAULIS[row]).reshape(256) for row in labels])/4
single=PAULIS.reshape(4,4)/2**.5
edges=list(combinations(range(4),2))
def ptm(V,base):
    R=base.conj()@np.kron(V,V.conj())@base.T
    assert abs(R.imag).max()<5e-14
    return R.real
def rotation(edge):
    P=tensor([PAULIS[3 if i in edge else 0] for i in range(4)])
    R=ptm((np.eye(16)+1j*P)/2**.5,basis)
    change=np.where(abs(np.diag(R))<.5)[0]
    src=np.argmax(abs(R[change]),axis=1)
    assert len(src)==128
    return change,src,np.sign(R[change,src])[:,None]
ROT=[rotation(edge) for edge in edges]
def calibrate(p):
    a,b=0.,.1
    for _ in range(56):
        x=(a+b)/2
        one=np.array([1.,(1-4*x/3)*(1-2*x),(1-4*x/3)*(1-2*x),1-4*x/3])
        err=1-(4+one.sum()**2)/20
        if err<p:a=x
        else:b=x
    return .5*(a+b)
def verify(path):
    with np.load(path) as rec:
        t=rec['theta']
        ideal=ptm(rec['target'],basis)
        K=rec['K']
    probs=[.0008,.005]
    lams=[calibrate(p) for p in probs]
    R=np.array([tensor([ptm(m,single) for m in K[0]])]*2)
    for row,k in zip(t,K[1:]):
        folded=abs((row+A)%(2*A)-A)
        M=np.zeros((4,4))
        for (a,b),v in zip(edges,folded):M[a,b]=M[b,a]=v/2
        w=M.sum(axis=1)
        q=w*abs(np.linalg.eigvalsh(M)).sum()/w.sum() if w.sum() else w
        for mat,lam in zip(R,lams):
            scatter=q/(q+A*(1-lam)/(2*lam))
            phase=lam*(w>0)
            factors=np.where(labels==0,1,1-4*scatter/3)*np.where((labels==1)|(labels==2),1-2*phase,1)
            mat*=factors.prod(axis=1,keepdims=True)
            for angle,(dest,src,sign) in zip(row,ROT):
                if angle:mat[dest]=np.cos(2*angle)*mat[dest]+np.sin(2*angle)*sign*mat[src]
        R=tensor([ptm(m,single) for m in k])@R
    return dict(zip(probs,(16+np.sum(R*ideal,axis=(1,2)))/272))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data={(r['id'],r['scheme'],float(r['p2'])):float(r['avg']) for r in csv.DictReader((HERE/'four_results.csv').open())}
    rows=[]
    for file in sorted((HERE/'four/circuits').glob('*.npz')):
        tag,name=file.stem.split('_')
        for p,value in verify(file).items():
            delta=abs(value-data[tag,name,p])
            assert delta<1e-10,(file,delta)
            rows.append(dict(id=tag,scheme=name,p2=p,avg_ptm=value,abs_diff=delta))
    assert len(rows)==len(data)==130
    with (HERE/'four_crosscheck.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(len(rows),'Maximum absolute PTM difference',max(r['abs_diff'] for r in rows))
