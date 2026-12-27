"""Direct fixed-degree homogeneous interpolation from cubic norms."""
from pathlib import Path
import math,subprocess,os
from time import perf_counter
from fractions import Fraction as F
import sys
BASE=Path(__file__).resolve().parent
if (BASE.parent/'qis63').is_dir():
    sys.path.append(str(BASE.parent/'qis63'))
    os.environ.setdefault('SU8_SRC',str(BASE.parent/'qis63'))
from selector.elimination import digest
from selector.projection import _Poly
from selector.perturb import _integer_form
import reduce294 as red
def grid():
    h=1
    while True:
        for u in range(1,h+1):
            if math.gcd(u,h)==1:
                yield u,h
                if u<h:yield h,u
        h+=1
def values(f,u,v):
    n=u*u+v*v
    m=(u**4,u**3*v,u*u*v*v,u*v**3,v**4)
    for M in (f.H,f.K):
        for j in range(2):
            for row in M:
                for entry in row:
                    for k in range(2):
                        z=sum(a*c[k] for a,c in zip(m,entry[j]))
                        if j==0:
                            z,r=divmod(z,n)
                            if r:raise ArithmeticError('unweighted H or K')
                        yield z
def eval_hom(arr,u,v):
    # f(u,v) with degree len(arr)-1 and v-index ascending.
    t=0;h=1
    for c in arr:t=t*u+c*h;h*=v
    return t
def nodes(f,V,d,extra=3):
    ba=red.spinor(_integer_form(V)[0]).coeffs() if d==294 else []
    if d==294 and len(ba)!=49:raise ArithmeticError('exceptional A degree')
    uv=grid(); samples=[];miss=0
    while len(samples)<d+1+extra:
        num=d+1+extra-len(samples)
        chart=[next(uv)for _ in range(num)]
        data=''.join(' '.join(format(x,'x') for x in (*values(f,u,v),u*u+v*v,eval_hom(ba,u,v) if d==294 else 1))+'\n' for u,v in chart)
        out=subprocess.run([str(BASE/'norm'),str(d)],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
        if len(out)!=num:raise ArithmeticError("sample count")
        for (u,v),s in zip(chart,out):
            if s=='skip':
                miss+=1
                if miss>144:raise ArithmeticError("non-regular slice")
                continue
            nums=[int(c,16)for c in s.split()]
            raw=F(*nums)
            samples.append((v*v-u*u,u*v,raw))
    return samples,miss
def interpolate(samples,d):
    # F(a,b) = w_i times products of (b_j x - a_j y) summed over i.
    grid=samples[:d+1]
    scale=math.lcm(*(v.denominator for a,b,v in samples))
    y=[v.numerator*(scale//v.denominator) for a,b,v in samples]
    content=math.gcd(*y)
    if not content:raise ArithmeticError('zero data')
    y=[z//content for z in y]
    det=[math.prod(c*x-z*b for j,(z,c,_) in enumerate(grid) if j!=i)
            for i,(x,b,_) in enumerate(grid)]
    w=math.lcm(*det)
    def tree(a,b):
        if b-a==1:
            x,m,_=grid[a]
            return _Poly([y[a]*(w//det[a])]),_Poly([-x,m])
        j=(a+b)//2
        l,dl=tree(a,j); r,dr=tree(j,b)
        return l*dr+r*dl,dl*dr
    poly,_=tree(0,d+1)
    coeff=poly.coeffs()
    if len(coeff)!=d+1:raise ArithmeticError('degree')
    for (a,b,_),k in zip(samples[d+1:],y[d+1:]):
        if eval_hom(coeff,b,a)!=k*w:raise ArithmeticError('hold-out mismatch')
    coeff=poly.primitive().coeffs()
    if coeff[-1]<0:coeff=[-x for x in coeff]
    return coeff
def direct(f,V,d,progress=None):
    if d not in (294,342,648):raise ValueError('expected 294, 342 or 648')
    t=perf_counter()
    samples,miss=nodes(f,V,d)
    t1=perf_counter()
    psi=interpolate(samples,d)
    t2=perf_counter()
    st=dict(projection_s=t1-t,quotient_s=t2-t1,samples=len(samples),skipped=miss,
          quotient_degree=d,quotient_bits=max(x.bit_length() for x in psi),quotient_sha256=digest(psi))
    if progress:progress('quotient_built',st)
    return psi,st
def compile_target(q,target,epsilon,radius=0,d=294,progress=None):
    """Call with backend compile63 or qis_v2, no monkey patch or unverified fallback.
    Failure to certify a lifted box raises ArithmeticError, not nonexistence.
    """
    t=perf_counter();p=q.validate(target,epsilon,radius)
    V,f,data=q._setup(target,epsilon,radius,progress)
    psi,stats=direct(f,V,d,progress)
    data.update(elimination=stats,project_s=perf_counter()-t)
    pair=q._lifted(target,epsilon,radius,V,f,psi,data,p,progress)
    if pair is None:raise ArithmeticError('no accepted lift; finite proposal inconclusive')
    blob,report=pair
    report.update(finite=data,requested_mode='direct'+str(d),elapsed_s=perf_counter()-t)
    return blob,report
