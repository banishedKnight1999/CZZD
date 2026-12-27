"""Local univariate isolation for the regular QIS63 proxy class.

The root proposal is never trusted. We evaluate the projected function in
the cubic quotient, with a dual variable for the spinor slope t. All
arithmetic here and in lift294.evaluate is outward dyadic interval arithmetic.
On a regular chart the ordinate z=t-1/t is strictly increasing for t>0.
See LOCAL.md for the equivalence to the degree-294 equation.
"""
from fractions import Fraction as F
from math import floor, ceil
import lift294 as lift
from selector import forms as fm
Unresolved = lift.Unresolved


def _evaluate(f, interval, work, derivative):
    """Norm over the monic cubic. Its zeros agree locally with S(t-1/t)."""
    D, C = lift.arithmetic(work)
    s = 1 << work
    z = D(0, 0)
    o = D(s, s)
    class Jet:
        __slots__ = ('v','d')
        def __init__(self, v, d=z):
            self.v, self.d = v,d
        def __neg__(self):
            return Jet(-self.v, -self.d)
        def __add__(self,y):
            if isinstance(y,Jet): return Jet(self.v+y.v,self.d+y.d)
            return Jet(self.v+y,self.d)
        __radd__=__add__
        def __sub__(self,y):return self+-y
        def __mul__(self,y):
            if isinstance(y,Jet):return Jet(self.v*y.v,self.v*y.d+self.d*y.v)
            if isinstance(y,(int,D)):return Jet(self.v*y,self.d*y)
            return NotImplemented
        __rmul__=__mul__
        def __truediv__(self,y):
            if isinstance(y,Jet):
                a=self.v/y.v
                return Jet(a,(self.d-a*y.d)/y.v)
            return Jet(self.v/y,self.d/y)
        def misses(self):return self.v.misses()

    def const(x):return Jet(x) if derivative else x
    zero = const(z)
    lo, hi = interval
    t = D(floor(lo*s), ceil(hi*s))
    if t.lo <= 0: raise Unresolved('spinor pole')
    if derivative:t=Jet(t,o)
    def coeff(a):
        return const(D(a*s//f.scale,-(-a*s//f.scale)))
    def part(cell,i,j):
        a,b,c,d,e=(coeff(v[j]) for v in cell[i])
        return a+t*(b+t*(c+t*(d+t*e)))
    def block(M,i):
        return [[(part(c,i,0),part(c,i,1)) for c in r] for r in M]
    H,G=block(f.H,0),block(f.H,1)
    def pm(i):
        return fm.moment([[fm.add(a,(i*b[0],i*b[1])) for a,b in zip(r,g)] for r,g in zip(H,G)])
    b0,b3,p,m=fm.moment(H),fm.moment(G),pm(1),pm(-1)
    b1,b2=(p-m)/2-b3,(p+m)/2-b0
    if not b3.misses():raise Unresolved('vanishing leading coefficient')
    C.modulus=[-a/b3 for a in (b2,b1,b0)]
    M,N=block(f.K,0),block(f.K,1)
    K=[[tuple(C(a,b,zero) for a,b in zip(x,y))for x,y in zip(r,g)]for r,g in zip(M,N)]
    q,L0=fm.polar(K)
    tr=sum(fm.dot(k,k) for row in K for k in row)
    if not q.norm().misses():raise Unresolved('Res(B,q)')
    if not (tr*tr-q).norm().misses():raise Unresolved('Res(B,e)')
    L=[[tuple(fm.Rad(a,b,q)for a,b in zip(z,y))for z,y in zip(l,k)]for l,k in zip(L0,K)]
    F0=fm.marker(L)
    A=F0.a*F0.a-q*(F0.b*F0.b)
    y=A.norm()
    if derivative:
        if not y.d.misses():raise Unresolved('norm derivative')
        return y.d.to_pair()
    return y.to_pair()


def _step(f, pair, work):
    low,high=pair
    # Strict interval-Newton inclusion proves both existence and uniqueness.
    a,b=_evaluate(f,pair,work,True)
    mid=(low+high)/2
    l,h=_evaluate(f,(mid,mid),work,False)
    quotients=(l/a,l/b,h/a,h/b)
    lo,hi=mid-max(quotients),mid-min(quotients)
    if not (low<lo<=hi<high):raise Unresolved('interval Newton')
    R=1<<work
    lo,hi=F(floor(lo*R)-1,R),F(ceil(hi*R)+1,R)
    if not (low<lo<hi<high):raise Unresolved('Newton rounding')
    return (lo,hi),1 if a>0 else -1


def verify(f,w,bits,*,max_work=6144):
    """Univariate root proof from untrusted chart coordinates, then adjugate lift.

    'bits' specifies the number of requested accurate bits in (c,T,t).
    'w' may be the witness supplied by selector.prepass.candidates. The proof
    of existence/uniqueness above does not require a valid input witness.
    """
    s=1<<w['working_bits']
    t=int(w['point'][1],16)
    h=int(w['radius'],16)
    if not (0<h<t):raise Unresolved('invalid interval')
    pair=(F(t-h,s),F(t+h,s))
    if w['reciprocal'][1]:pair=(1/pair[1],1/pair[0])
    work=max(512,bits+320,w['bits']+224)
    last=''
    while work<=max_work:
        try:
            narrow,sign=_step(f,pair,work)
            zpair=tuple(t-1/t for t in narrow)
            result=lift.evaluate(f,zpair,bits,work)
            if not result['positive']:raise Unresolved('nonphysical branch')
            result.update(norm_derivative_sign=sign,isolating_t=pair,refined_t=narrow)
            return result
        except Unresolved as err:
            last=str(err)
            if last in ('norm derivative','nonphysical branch'):break
            work*=2
    raise Unresolved('local294: '+last)
