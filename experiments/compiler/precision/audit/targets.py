"""Common targets. Recompute at high precision from the same binary Gaussian draws."""
import numpy as np
import mpmath as mp
from functools import lru_cache
ids=range(504)
seed=8327019
def draw(i):
    gen=np.random.Generator(np.random.PCG64([seed,i]))
    if i<500:return gen.standard_normal((2,8,8))
    return gen.standard_normal(3)
def name(i):
    return 'Haar' if i<500 else {500:'Toffoli',501:'Fredkin',502:'QFT3',503:'Heisenberg'}.get(i,'Near identity')
def mp_target(i,dps=100):
    with mp.workdps(dps):
        g=draw(i)
        if i<500:
            Q=mp.matrix(8)
            for j in range(8):
                u=mp.matrix([mp.mpc(float(g[0,k,j]),float(g[1,k,j])) for k in range(8)])
                for k in range(j):
                    v=Q[:,k]
                    u-=v*(v.H*u)[0]
                Q[:,j]=u/mp.norm(u)
            Q[:,7]*=mp.conj(mp.det(Q))
            return Q
        I=mp.eye(8)
        if i in (500,501):
            Q=mp.eye(8)
            a,b=(6,7) if i==500 else (5,6)
            Q[a,a]=Q[b,b]=0
            Q[a,b]=Q[b,a]=1
            return Q*mp.exp(-mp.j*mp.pi/8)
        if i==502:
            Q=mp.matrix([[mp.exp(2*mp.pi*mp.j*j*k/8)/mp.sqrt(8) for k in range(8)] for j in range(8)])
            return Q*mp.exp(-mp.j*mp.arg(mp.det(Q))/8)
        if i==503:
            # exp(-i t(XX+YY+ZZ))=exp(i t)*exp(-2 i t SWAP) on adjacent spins.
            Q=mp.eye(8)
            t=mp.mpf(1)/5
            for x,y in [(4,2),(2,1)]:
                P=mp.matrix(8)
                for j in range(8):
                    k=(j^x^y) if bool(j&x)!=bool(j&y) else j
                    P[k,j]=1
                Q=mp.exp(mp.j*t)*(mp.cos(2*t)*I-mp.j*mp.sin(2*t)*P)*Q
            return Q
        v=mp.matrix([float(x) for x in g]);v/=mp.norm(v)
        M=mp.matrix([[v[2],v[0]-mp.j*v[1]],[v[0]+mp.j*v[1],-v[2]]])
        Q=mp.matrix(8)
        for j,d in enumerate([3,-1,-1,-1]):
            t=mp.mpf(2*d)/256
            for a in range(2):
                for b in range(2):Q[4*a+j,4*b+j]=int(a==b)*mp.cos(t)+mp.j*M[a,b]*mp.sin(t)
        return Q
@lru_cache(None)
def target(i):
    return np.array(mp_target(i,70).tolist(),dtype=np.complex128)
if __name__=='__main__':
    for i in (0,1,500,501,502,503,504):
        U=target(i)
        print(i,name(i),np.linalg.norm(U.conj().T@U-np.eye(8)),np.linalg.det(U))
