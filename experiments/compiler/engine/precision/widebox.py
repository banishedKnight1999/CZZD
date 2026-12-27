"""Independent integer proof of a unique exact 63-coordinate inverse in a rational box."""
from math import isqrt
from pathlib import Path
import sys,json
import codec63 as c
from codec63 import F,need
def step(P,m,v,d):
    def row(col):
        out=[None]*8
        if not v:
            for j,(a,b) in enumerate(col):
                out[j]=(a,b) if not j&2 else (-b,a) if j&4 else (b,-a)
        elif len(v)==2:
            c,s=v
            for j,(a,b) in enumerate(col):
                t=s if (j&m).bit_count()%2==0 else -s
                out[j]=((a*c-b*t)//d,(a*t+b*c)//d)
        else:
            w,x,y,z=v
            for j,(a,b) in enumerate(col):
                if j&m: continue
                h,k=col[j|m]
                out[j]=((w*a-z*b+y*h-x*k)//d,(z*a+w*b+x*h+y*k)//d)
                out[j|m]=((-y*a-x*b+w*h+z*k)//d,(x*a-y*b-z*h+w*k)//d)
        return out
    return [row(col) for col in P]

def logcoords(B,C):
    def cell(j,k):
        a=b=0
        for (x,y),(s,t) in zip(B[j],C[k]):
            a+=x*s+y*t
            b+=x*t-y*s
        return a,b
    z=cell(7,7)[1]
    return [cell(i,i)[1]-z for i in range(7)]+[v for i in range(8) for j in range(i) for v in cell(i,j)]

def data(target,seed,Q):
    from dual import codec
    c=codec(seed)
    U,h=c._target(target)
    c._su8(U,h)
    ps,sg,f=c.read_frame(seed)
    W,d=c.reconstruct(c.decode(seed))
    E=c._square(W,d,U,h)*Q*Q
    e=0 if E==0 else 1+isqrt(E-1)//(d*h)
    P=c.identity(Q);J=[None]*63
    for _,m,k,v,d,dv in c.factors(ps,sg,f,True):
        B=step(P,m,v,d)
        for j,u in enumerate(dv):
            J[k+j]=[x//Q for x in logcoords(B,step(P,m,u,d*d))]
        P=B
    return list(zip(*J)),e

def rounded(seed,p):
    from dual import codec
    c=codec(seed)
    ps,sg,f=c.read_frame(seed)
    N=(1<<(p+8))-1;n=(1<<(ps+8))-1
    v=[round(F(t*N,n)) for t in f]
    gap=min(F(1,2)-abs(F(t*N,n)-k) for t,k in zip(f,v))
    return c.pack(p,sg,v),gap/N

def certify(target,cert):
    need(cert['format']=='QIS63-exact/1','format')
    seed=bytes.fromhex(cert['seed'])
    from dual import codec
    c=codec(seed)
    p=cert['p'];ps,sg,f=c.read_frame(seed)
    need(type(p)is int and 1<=p<ps,'precision')
    h=cert['radius_bits']
    need(type(h)is int and p<h<=ps+8,'box radius')
    C=cert['C'];m=63;R=1<<48;Q=1<<(ps+40)
    need(len(C)==m and all(len(row)==m and all(type(x)is int and abs(x)<1<<512 for x in row) for row in C),'preconditioner')
    J,e=data(target,seed,Q)
    r=F(1,1<<h)
    need(F(e,Q)+2*m*r<F(1,2),'phase chart')
    delta=F(16384+4*e,Q)+64*m*r
    JT=list(zip(*J));ratio=F(0)
    for i,row in enumerate(C):
        z=sum(abs(x) for x in row)
        eps=sum(abs(R*Q*(i==j)-sum(a*b for a,b in zip(row,JT[j]))) for j in range(m))
        alpha=F(eps,R*Q)+F(m*z,R)*delta
        ratio=max(ratio,F(2*e*z,R*Q)/r+alpha)
    need(ratio<1,'no contraction')
    word,gap=rounded(seed,p)
    need(gap>r and cert['word']==word.hex(),'rounding cell')
    result=c.verify(word,target,F(1,1<<p))
    return dict(result,exact_algebraic=True,isolated_variables=m,radius_bits=h,
          ratio=c._text(ratio),margin=c._text(gap-r),center_frob=c._text(F(e,Q)),seed_p=ps)

def make(target,seed,p):
    import numpy as np
    from dual import codec
    c=codec(seed)
    ps=c.read_frame(seed)[0];Q=1<<(ps+40)
    J,e=data(target,seed,Q)
    inv=np.linalg.inv(np.array([[v/Q for v in row]for row in J]))
    C=[[round(float(v)*(1<<48)) for v in row] for row in inv]
    b,gap=rounded(seed,p)
    last='no suitable radius'
    for hh in dict.fromkeys((p+35,(ps+p)//2,p+23,ps-14,p+15,ps)):
        if not p<hh<=ps+8:continue
        cert=dict(format='QIS63-exact/1',p=p,seed=seed.hex(),word=b.hex(),C=C,radius_bits=hh)
        try:return cert,certify(target,cert)
        except ValueError as exc:last=str(exc)
    raise ArithmeticError(last)

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('target',type=Path);ap.add_argument('certificate',type=Path)
    ap.add_argument('--seed',type=Path);ap.add_argument('--p',type=int,default=27)
    opt=ap.parse_args();u=c._read(opt.target)
    if opt.seed:
        cert,check=make(u,opt.seed.read_bytes(),opt.p)
        opt.certificate.write_text(json.dumps(cert,separators=(',',':')))
    else:check=certify(u,c._read(opt.certificate))
    print(json.dumps(check,indent=2))

