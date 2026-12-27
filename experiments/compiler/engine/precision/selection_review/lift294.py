"""Rational univariate lifting for the degree-294 selection proof.

All selection decisions use outward integer arithmetic. The serialized
representation presupposes the exact projection for the same V, as supplied
by the companion projectors. Never trust an unbound external polynomial.
Caution: selector.forms uses input coordinate T such that x=n e+T h,
so T=c*(t+1/t). Its scaled radical is positive iff the paper's radical is.
"""
from pathlib import Path
import sys,os,math
from fractions import Fraction as F
base=Path(__file__).resolve().parent
default=base.parent/'qis63'
if not default.is_dir():default=base.parents[1]/'SU8_QIS_v2_1'
src=Path(os.getenv('SU8_SRC',default))
sys.path.insert(0,str(src))
from selector import forms as fm, isolate,perturb as pe
class Unresolved(Exception):pass

def arithmetic(prec):
    S=1<<prec
    class D:
        __slots__=('lo','hi')
        def __init__(self,lo,hi):
            assert type(lo)==type(hi)==int and lo<=hi
            self.lo,self.hi=lo,hi
        def __neg__(self):return D(-self.hi,-self.lo)
        def __add__(a,b):
            if type(b)==int:return D(a.lo+b*S,a.hi+b*S)
            return D(a.lo+b.lo,a.hi+b.hi)
        __radd__=__add__
        def __sub__(a,b):return a+-b
        def __rsub__(a,b):return -a+b
        def __mul__(a,b):
            if type(b)==int:
                l,u=a.lo*b,a.hi*b
                return D(min(l,u),max(l,u))
            if type(b)!=D:return NotImplemented
            v=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
            return D(min(v)>>prec,-(-max(v)>>prec))
        __rmul__=__mul__
        def __truediv__(a,b):
            if type(b)==int and b>0:return D(a.lo//b,-(-a.hi//b))
            if b.lo<=0<=b.hi:raise Unresolved('division interval touches zero')
            pairs=[(x<<prec,y)for x in (a.lo,a.hi)for y in (b.lo,b.hi)]
            return D(min(x//y for x,y in pairs),max(-(-x//y) for x,y in pairs))
        def __rtruediv__(a,b):return D(b*S,b*S)/a
        def sqrt(a):
            if a.lo<=0:raise Unresolved('radicand interval touches zero')
            return D(math.isqrt(a.lo*S),1+math.isqrt(a.hi*S-1))
        def to_pair(a):return F(a.lo,S),F(a.hi,S)
        def misses(a):return a.lo>0 or a.hi<0
    class C:
        """Cubic quotient by the true leading coefficient."""
        __slots__=('a','b','d')
        def __init__(self,a,b,d):self.a,self.b,self.d=a,b,d
        def __add__(x,y):
            if type(y) is C:return C(x.a+y.a,x.b+y.b,x.d+y.d)
            return C(x.a+y,x.b,x.d)
        __radd__=__add__
        def __neg__(x):return C(-x.a,-x.b,-x.d)
        def __sub__(x,y):return x+(-y)
        def __mul__(x,y):
            if type(y)!=C:return C(x.a*y,x.b*y,x.d*y)
            a,b,d=x.a,x.b,x.d
            i,j,k=y.a,y.b,y.d
            u,v,w=C.modulus
            z=d*k
            t=d*j+b*k+u*z
            return C(a*i+w*t,a*j+b*i+w*z+v*t,a*k+b*j+d*i+v*z+u*t)
        __rmul__=__mul__
        def coeff(x):return x.a,x.b,x.d
        def shift(x):
            u,v,w=C.modulus
            return C(x.d*w,x.a+v*x.d,x.b+u*x.d)
        def adj(x):
            # Last row of adj(M), M=[x,c*x,c^2*x] in the cubic quotient.
            a,b,d=x.coeff()
            i,j,k=x.shift().coeff()
            return b*k-d*j,d*i-a*k,a*j-b*i
        def norm(x):
            return sum(a*b for a,b in zip(x.adj(),x.shift().shift().coeff()))
    return D,C

def evaluate(f,zinterval,bits,working):
    D,C=arithmetic(working)
    S=1<<working
    lo,hi=zinterval
    z=D(math.floor(lo*S),math.ceil(hi*S))
    w=(z*z+4).sqrt()
    # Rationalize the small difference for a negative root.
    t=(z+w)/2 if z.lo>=0 else 2/(w-z)
    def scale(a):return D(a*S//f.scale,-(-a*S//f.scale))
    def part(cell,index,k):
        x=0
        for y in reversed(cell[index]):x=t*x+scale(y[k])
        return x
    def split(cell,index):return tuple(part(cell,index,k)for k in (0,1))
    def block(mat,index):return [[split(cell,index)for cell in row]for row in mat]
    H,G=block(f.H,0),block(f.H,1)
    def pm(s):
        return fm.moment([[fm.add(a,(s*b[0],s*b[1]))for a,b in zip(rr,ss)]for rr,ss in zip(H,G)])
    B0,B3,p,m=fm.moment(H),fm.moment(G),pm(1),pm(-1)
    B1,B2=(p-m)/2-B3,(p+m)/2-B0
    if not B3.misses():raise Unresolved('leading coefficient')
    C.modulus=[-a/B3 for a in (B2,B1,B0)]
    zero=D(0,0)
    M,N=block(f.K,0),block(f.K,1)
    K=[[tuple(C(a,b,zero)for a,b in zip(x,y))for x,y in zip(rr,ss)]for rr,ss in zip(M,N)]
    q,L0=fm.polar(K)
    # At a common input spinor of f+ and f- the trace-plane argument
    # gives Res(B,q)=0. Thus Q != 0 also excludes a spurious A-zero.
    if not q.norm().misses():raise Unresolved('Res(B,q)')
    L=[[tuple(fm.Rad(a,b,q) for a,b in zip(z,w)) for z,w in zip(l,k)] for l,k in zip(L0,K)]
    F0=fm.marker(L)
    Z=F0.a*F0.a-q*(F0.b*F0.b)
    v=Z.adj()
    cin=v[1]/v[0]
    def row(X):return sum(a*b for a,b in zip(v,X.coeff()))
    r=-row(F0.a)/row(F0.b)
    if not r.misses():raise Unresolved('radical sign')
    if r.lo>0:
        Ht,Kt=fm.blocks(f,cin,t,scale)
        a,b,qr=fm.equations(Ht,Kt,lambda x:x.sqrt())
        if a.misses() or b.misses() or (r*r-qr).misses():
            raise ArithmeticError('positive branch failed the interval consistency check')
    c=cin/w
    result=dict(t=t.to_pair(),T=cin.to_pair(),c=c.to_pair())
    for a,b in result.values():
        if (b-a)*(1<<bits)>max(1,a,-b):raise Unresolved('width')
    return dict(z=zinterval,**result,scaled_radical=r.to_pair(),positive=r.lo>0,work=working)

def refine(psi,pair,work):
    # Certified interval Newton, seeded by a closed isolating interval.
    # The new interval always contains the same zero by the mean value theorem.
    prec=work+16;S=1<<prec
    D,_=arithmetic(prec)
    y=D(math.floor(pair[0]*S),math.ceil(pair[1]*S))
    while y.hi-y.lo>4:
        mid=(y.lo+y.hi)//2;m=D(mid,mid)
        der,val=0,0
        for k in range(len(psi)-1,-1,-1):
            val=m*val+psi[k]
            if k:der=y*der+k*psi[k]
        if not der.misses():raise Unresolved("Newton derivative ambiguous")
        t=m-val/der
        a=max(t.lo,y.lo);b=min(t.hi,y.hi)
        if a>b:raise ArithmeticError("root enclosure lost")
        if b-a>=(y.hi-y.lo)//2:raise Unresolved("Newton insufficient")
        y=D(a,b)
    return max(pair[0],F(y.lo,S)),min(pair[1],F(y.hi,S))

def roots(psi,work):
    for p in isolate.intervals(psi,128):
        try:yield refine(psi,p,work)
        except Unresolved:
            # Exact fallback. Isolation may return a different enumeration.
            idx=sorted(isolate.intervals(psi,128)).index(p)
            yield sorted(isolate.intervals(psi,work))[idx]

def lifts(V,psi,bits=90,all_roots=False,max_work=8192):
    """One positive result or all isolated roots with explicit sign.

    Inputs are trusted mathematical V and Psi(V). Set max_work=None for
    unbounded refinement on the residue-protected proxy class. For other
    inputs the optional finite budget may end inconclusively.
    """
    if len(psi)!=295 or psi[-1]==0:raise ValueError('a degree 294 projection is required')
    if not pe.four_certificate(V)['passed']:raise ValueError('the target did not pass four tests')
    f=fm.frame(V)
    if not isinstance(bits,int) or bits<1:raise ValueError('positive integer bits required')
    work=max(640,2*bits)
    if max_work is not None and max_work<work:raise Unresolved('initial precision exceeds budget')
    while max_work is None or work<=max_work:
        unresolved=[]; rows=[]
        for pair in roots(psi,work):
            try:
                item=evaluate(f,pair,bits,work)
            except Unresolved as exc:
                unresolved.append(str(exc));continue
            if item['positive'] and not all_roots:return [item]
            rows.append(item)
        if not unresolved:
            if not any(v['positive']for v in rows):raise ArithmeticError('no compatible real root')
            return rows
        work*=2
    raise Unresolved('refinement budget exhausted, last issues '+repr(unresolved[:3]))

