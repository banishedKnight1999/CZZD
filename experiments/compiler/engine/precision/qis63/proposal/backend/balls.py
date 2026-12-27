"""Outward integer dyadic enclosures of the exact manuscript expressions.

All elementary operations enclose by integer division. No test resolves an
overlapping interval by its midpoint or treats a small residual as zero.
"""
import os
from math import isqrt
from fractions import Fraction
import numpy as np
BITS=int(os.environ.get('SU8_BITS','3072'))
S=1<<BITS
class Unresolved(ArithmeticError):pass
def _raw(a,b):
    if a>b:raise ValueError('inverted enclosure')
    v=object.__new__(q);v.lo=a;v.hi=b
    return v
def _scalar(x):
    if isinstance(x,q):return x
    if isinstance(x,(int,np.integer)):return _raw(int(x)<<BITS,int(x)<<BITS)
    if isinstance(x,(str,Fraction)):
        f=Fraction(x);u=f.numerator<<BITS;d=f.denominator
        return _raw(u//d,-((-u)//d))
    if isinstance(x,c) and x.imag.lo==x.imag.hi==0:return x.real
    raise TypeError(type(x))
def prod(a,b,c,d):
    if a>=0:
        if c>=0:return a*c,b*d
        if d<=0:return b*c,a*d
        return b*c,b*d
    if b<=0:
        if c>=0:return a*d,b*c
        if d<=0:return b*d,a*c
        return a*d,a*c
    if c>=0:return a*d,b*d
    if d<=0:return b*c,a*c
    return min(a*d,b*c),max(a*c,b*d)
class q:
    __slots__=('lo','hi')
    def __new__(cls,x=0,d=None):return _scalar(x if d is None else Fraction(x,d))
    @staticmethod
    def interval(a,b):return _raw(q(a).lo,q(b).hi)
    def bounds(self):return Fraction(self.lo,S),Fraction(self.hi,S)
    def __repr__(self):return 'q(%.8g ± 2^%d)'%(self.lo/S,(self.hi-self.lo).bit_length()-BITS)
    @property
    def real(self):return self
    @property
    def imag(self):return q(0)
    def conjugate(self):return self
    def __neg__(self):return _raw(-self.hi,-self.lo)
    def __pos__(self):return self
    def __abs__(self):
        if self.lo>=0:return self
        if self.hi<=0:return -self
        return _raw(0,max(-self.lo,self.hi))
    def sign(self):
        if self.lo>0:return 1
        if self.hi<0:return -1
        if self.lo==self.hi==0:return 0
        raise Unresolved('unseparated sign '+repr(self))
    def __bool__(self):return bool(self.sign())
    def __lt__(self,y):return (self-q(y)).sign()<0
    def __le__(self,y):return (self-q(y)).sign()<=0
    def __gt__(self,y):return (self-q(y)).sign()>0
    def __ge__(self,y):return (self-q(y)).sign()>=0
    def __eq__(self,y):
        if isinstance(y,(np.ndarray,c)):return NotImplemented
        if y is self:return True
        return not (self-q(y)).sign()
    def __add__(self,y):
        if isinstance(y,(np.ndarray,c)):return NotImplemented
        y=q(y);return _raw(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __sub__(self,y):
        if isinstance(y,(np.ndarray,c)):return NotImplemented
        y=q(y);return _raw(self.lo-y.hi,self.hi-y.lo)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if isinstance(y,(np.ndarray,c)):return NotImplemented
        y=q(y)
        a,b=prod(self.lo,self.hi,y.lo,y.hi)
        return _raw(a>>BITS,-((-b)>>BITS))
    __rmul__=__mul__
    def reciprocal(self):
        if self.lo<=0<=self.hi:raise Unresolved('division through zero '+repr(self))
        return _raw((1<<(2*BITS))//self.hi,-((-(1<<(2*BITS)))//self.lo))
    def __truediv__(self,y):
        if isinstance(y,(np.ndarray,c)):return NotImplemented
        return self*q(y).reciprocal()
    def __rtruediv__(self,y):return self.reciprocal()*y
    def __pow__(self,n):
        if not isinstance(n,(int,np.integer)):return NotImplemented
        if n==0:return q(1)
        if n<0:return self.reciprocal()**(-n)
        if n==1:return self
        if n==2:
            u=abs(self)
            return _raw((u.lo*u.lo)>>BITS,-((-u.hi*u.hi)>>BITS))
        r=(self**(n//2))**2
        return self*r if n%2 else r
    def sqrt(self):return sqrt(self)
class c:
    __slots__=('real','imag')
    def __init__(self,x=0,y=0):
        if isinstance(x,c):self.real=x.real;self.imag=x.imag+q(y)
        else:self.real=q(x);self.imag=q(y)
    def __repr__(self):return 'c(%r,%r)'%(self.real,self.imag)
    def conjugate(self):return c(self.real,-self.imag)
    conj=conjugate
    def __abs__(self):return sqrt(self.real**2+self.imag**2)
    def __neg__(self):return c(-self.real,-self.imag)
    def __pos__(self):return self
    def __add__(self,y):
        if isinstance(y,np.ndarray):return NotImplemented
        if not isinstance(y,c):return c(self.real+y,self.imag)
        return c(self.real+y.real,self.imag+y.imag)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        if isinstance(y,np.ndarray):return NotImplemented
        if not isinstance(y,c):return c(self.real*y,self.imag*y)
        return c(self.real*y.real-self.imag*y.imag,self.real*y.imag+self.imag*y.real)
    __rmul__=__mul__
    def reciprocal(self):return self.conjugate()*(self.real**2+self.imag**2).reciprocal()
    def __truediv__(self,y):
        if isinstance(y,np.ndarray):return NotImplemented
        if isinstance(y,c):return self*y.reciprocal()
        return self*q(y).reciprocal()
    def __rtruediv__(self,y):return self.reciprocal()*y
    def __pow__(self,n):
        if n<0:return self.reciprocal()**(-n)
        if n==0:return c(1)
        if n==1:return self
        r=self**(n//2);r=r*r
        return self*r if n%2 else r
    def __eq__(self,y):
        if y is self:return True
        if isinstance(y,np.ndarray):return NotImplemented
        v=self-y
        if any(t.lo>0 or t.hi<0 for t in (v.real,v.imag)):return False
        return not v.real.sign() and not v.imag.sign()
    def __bool__(self):return not self==0
def sqrt(x):
    x=q(x)
    if x.lo<0:raise Unresolved('negative sqrt '+repr(x))
    a=isqrt(x.lo<<BITS);b=isqrt(x.hi<<BITS)
    return _raw(a,b+int(b*b!=(x.hi<<BITS)))
def vec(xs):return np.array([q(x) for x in xs],dtype=object)
def mat(rows):return np.array([[c(x) for x in row] for row in rows],dtype=object)
def eye(n):return mat([[int(i==j) for j in range(n)] for i in range(n)])
def diag(xs):
    xs=list(xs);return mat([[z if i==j else 0 for j in range(len(xs))] for i,z in enumerate(xs)])
def dag(a):return a.conjugate().T
def kron(a,*rest):
    for b in rest:a=np.kron(a,b)
    return a
def tr(a):return sum(a.diagonal())
def det(a):
    if len(a)==1:return a[0,0]
    if len(a)==2:return a[0,0]*a[1,1]-a[0,1]*a[1,0]
    return sum(((-1)**j)*z*det(np.delete(a[1:,:],j,axis=1)) for j,z in enumerate(a[0]))
def inv(a):
    n=len(a)
    b=mat(a);u=eye(n)
    for i in range(n):
        p=max(range(i,n),key=lambda j:abs(b[j,i]).lo)
        if i!=p:
            b[[i,p]]=b[[p,i]];u[[i,p]]=u[[p,i]]
        t=b[i,i].reciprocal()
        b[i]=b[i]*t;u[i]=u[i]*t
        for j in range(n):
            if i!=j:
                k=b[j,i]
                b[j]=b[j]-b[i]*k;u[j]=u[j]-u[i]*k
    return u
def norm(v):return sqrt(sum(x.real**2+x.imag**2 for x in v))
def unit(v):return np.asarray(v,dtype=object)/norm(v)
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def cross(u,v):return vec(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))
I=c(0,1);I2=eye(2)
X=mat([[0,1],[1,0]]);Y=mat([[0,-I],[I,0]]);Z=diag([1,-1]);P=(X,Y,Z)
def axis(v):return X*v[0]+Y*v[1]+Z*v[2]
def axis_of(h):return vec(tr(h@a).real/2 for a in P)
def quat(a):return vec([tr(a).real/2]+[tr(a@p).imag/2 for p in P])
def qmat(v):return I2*v[0]+axis(v[1:])*I
def circle_sqrt(z):
    z=c(z)
    if (z.real+1).sign()==0:return I
    a=sqrt((1+z.real)/2);return c(a,z.imag/(2*a))
def pair(x,y):
    n2=x**2+y**2
    return c(1) if n2.sign()==0 else c(x,y)/sqrt(n2)
def rot(a,z):return eye(len(a))*z.real+a*(I*z.imag)
def basis(v):
    x,y,z=v
    if z>=0:
        a=sqrt((1+z)/2);b=c(x,y)/(2*a)
    else:
        b=sqrt((1-z)/2);a=c(x,-y)/(2*b)
    return mat([[a,-b.conjugate()],[b,a.conjugate()]])

def _horner(coefs,x):
    y=coefs[-1]
    for z in reversed(coefs[:-1]):y=y*x+z
    return y

def _all_simple(coeff,left,right):
    """Separate all real simple roots by recursion on the formal derivative.

    A distinct Hermitian spectrum implies strict interlacing. Opposite endpoint
    signs give existence on each subinterval, and the degree gives uniqueness.
    Interval Newton intersections retain the actual root, never its midpoint.
    """
    n=len(coeff)-1
    if n==1:return [-coeff[0]/coeff[1]]
    dp=[x*i for i,x in enumerate(coeff)][1:]
    critical=_all_simple(dp,left,right)
    cuts=[left]+[_raw((x.lo+x.hi)//2,(x.lo+x.hi)//2) for x in critical]+[right]
    signs=[_horner(coeff,x).sign() for x in cuts]
    if any(a*b!=-1 for a,b in zip(signs,signs[1:])):raise Unresolved('No simple interlacing of all roots')
    out=[]
    for a,b,sig in zip(cuts,cuts[1:],signs):
        lo,hi=a.lo,b.hi
        for step in range(2*BITS+20):
            m=(lo+hi)//2;mid=_raw(m,m);w=hi-lo
            if w<=2:break
            f=_horner(coeff,mid)
            d=_horner(dp,_raw(lo,hi))
            if d.lo>0 or d.hi<0:
                z=mid-f/d
                l=max(z.lo,lo);r=min(z.hi,hi)
                if l>r:raise ArithmeticError('empty Newton intersection')
                lo,hi=l,r
                if 4*(hi-lo)>=3*w:break
            else:
                # A symmetric midpoint may be the exact zero of an odd
                # derivative. Only use a split with a certified sign.
                for cut in (m, m-w//8, m+w//8, m-w//4, m+w//4):
                    h=f if cut==m else _horner(coeff,_raw(cut,cut))
                    if h.lo==h.hi==0:
                        lo=hi=cut
                        break
                    if h.lo>0 or h.hi<0:
                        if h.sign()==sig:lo=cut
                        else:hi=cut
                        break
                else:raise Unresolved('Unresolved split near a critical point')
        else:raise Unresolved('No isolation')
        out.append(_raw(lo,hi))
    return out

def eig_herm(A):
    """Outward spectral decomposition for the simple Hermitian case."""
    n=len(A);a=mat(A);E=eye(n)
    if all(abs(a[i,j]).hi==0 for i in range(n) for j in range(n) if i!=j):
        order=sorted(range(n),key=lambda j:a[j,j].real)
        return vec(a[j,j].real for j in order),E[:,order]
    p=[q(1)];B=E
    for k in range(1,n+1):
        b=a@B;pk=-tr(b).real/k
        p.append(pk);B=b+E*pk
    bound=max(sum(abs(z).hi for z in row) for row in a)+S
    lam=_all_simple(p[::-1],_raw(-bound,-bound),_raw(bound,bound))
    columns=[]
    for value in lam:
        T=a-E*value
        # The adjugate projects onto a simple kernel. Choose a provably
        # nonzero column and rephase the first nonzero coordinate to be real positive.
        minors=[[(-1)**(i+j)*det(np.delete(np.delete(T,i,axis=0),j,axis=1))
                 for j in range(n)] for i in range(n)]
        col=max(minors,key=lambda u:max(abs(z).lo for z in u))
        pivot=next(z for z in col if abs(z).sign())
        v=unit(np.asarray(col,dtype=object))*(pivot.conjugate()/abs(pivot))
        columns.append(v)
    return vec(lam),np.stack(columns,axis=1)

def polar(a):
    """Polar map through the absolutely convergent inverse sqrt binomial series."""
    E=eye(len(a));H=E-dag(a)@a
    r=max(sum(abs(z).hi for z in row) for row in H)
    if 2*r<S:
        power=E;total=E;k=0;bound=r
        while bound>4:
            k+=1
            power=(power@H)*q(2*k-1,2*k)
            total=total+power
            bound=-((-bound*r)>>BITS)
        # sum of omitted absolute coefficients <= r^(k+1)/(1-r)
        tail=_raw(-2*bound,2*bound)
        return a@(total+c(tail,tail))
    vals,V=eig_herm(dag(a)@a)
    return a@V@diag([1/sqrt(x) for x in vals])@dag(V)
