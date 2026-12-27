"""Integer chord iteration after a finite proposal. Only a fresh full box check accepts."""
import codec63 as c,box63 as bx
from fractions import Fraction as F
from math import gcd
def improve(T,b,prec,rounds=5):
    from dual import codec
    c=codec(b)
    import numpy as np
    m=63;Q=1<<(prec+40);N=(1<<(prec+8))-1;R=1<<48
    t0,sign,old=c.read_frame(b);n=(1<<(t0+8))-1
    U,d=c._target(T)
    grid=c._grid(U,d,Q)
    f=[round(F(x*N,n)) for x in old]
    for step in range(rounds):
        P=c.identity(Q)
        J=[None]*m if step==0 else None
        for _,mask,k,v,h,dv in c.factors(prec,sign,f,step==0):
            B=bx.step(P,mask,v,h)
            for i,w in enumerate(dv):
                J[k+i]=[x//Q for x in bx.logcoords(B,bx.step(P,mask,w,h*h))]
            P=B
        if step==0:
            inv=np.linalg.inv(np.array([[a/Q for a in row] for row in zip(*J)]))
            C=[[round(float(x)*R)for x in row] for row in inv]
        res=bx.logcoords(grid,P)
        shift=[round(F(N*sum(x*y for x,y in zip(row,res)),R*Q**2))for row in C]
        f=[t-v for t,v in zip(f,shift)]
        if max(map(abs,f))>N:
            for _,_,k,kind in c.schedule():
                if k is None:continue
                ss=f[k:k+len(kind)];r=sum(z*z for z in ss)
                if max(map(abs,ss))>N:
                    f[k:k+len(kind)]=[round(F(-z*N*N,r))for z in ss];sign=-sign
                    return improve(T,c.pack(prec,sign,f),prec,rounds-step-1) if step+1<rounds else c.pack(prec,sign,f)
        if max(map(abs,shift))<=1:break
    return c.pack(prec,sign,f)

def target_from_pairs(M,d):
    g=gcd(d,*(x for row in M for z in row for x in z))
    return dict(denominator=d//g,real_numerators=[[a//g for a,b in row]for row in M],
                imag_numerators=[[b//g for a,b in row]for row in M])

def trial(T,b,p=27,prec=90):
    from dual import codec
    c=codec(b)
    c.verify(b,T,F(1,1<<c.read_frame(b)[0]))
    new=improve(T,b,prec)
    return bx.make(T,new,p)

