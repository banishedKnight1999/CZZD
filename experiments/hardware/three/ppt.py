"""Numerical PPT dual lower bounds on minimum pure-state fidelity."""
import os
for v in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]='1'
import numpy as np
from pathlib import Path
import sys, csv,time,argparse
PTH=Path(__file__).resolve().parent
S=np.eye(64).reshape(8,8,64)
P=np.stack([(S[i,j]+S[j,i])/np.sqrt(2+2*(i==j)) for i in range(8) for j in range(i+1)]).T.copy().astype(complex)
def pt(D):return D.reshape(8,8,8,8).transpose(2,1,0,3).reshape(64,64)
def primal(D):
    return P.T@pt(D)@P
def adj(B):
    return pt(P@B@P.T)
def check(T,D,v):
    x=np.kron(v,v)
    w=P.T@x
    y=np.kron(v.conj(),v)
    assert abs(w.conj()@primal(D)@w-y.conj()@D@y)<1.e-10
    assert abs(w.conj()@primal(T)@w-y.conj()@T@y)<1.e-10
def solve(T,goal,it=40,verbose=False):
    H=primal((T+T.conj().T)*.5)
    target=H-goal*np.eye(36)
    best=np.inf
    D=Z=np.zeros((64,64),complex)
    for k in range(it+1):
        x,V=np.linalg.eigh(target-primal(Z))
        if verbose and k in (0,1,2,4,8,16,24,32,48,64,96,128,it):
            print('iter',k,'est',x[0]+np.linalg.eigvalsh(Z)[0],'witness',goal,flush=True)
        if k==it: break
        m=(x<0).sum()
        if not m: break
        R=(V[:,:m]*x[:m])@V[:,:m].conj().T
        J=Z+adj(R)
        y,U=np.linalg.eigh(J)
        f=(y<0).sum()
        A=J-(U[:,:f]*y[:f])@U[:,:f].conj().T
        Z=A+(k/(k+3))*(A-D)
        D=A
    # No assumption of convergence required. Use eigenvalue bound on the final projected iterate.
    D=(D+D.conj().T)*.5
    low=np.linalg.eigvalsh(H-primal(D))[0]+np.linalg.eigvalsh(D)[0]
    return float(low),D
