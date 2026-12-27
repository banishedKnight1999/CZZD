"""Exact integer equations on RP^1 x RP^1, also evaluated on numerical jets."""
from pathlib import Path
import sys
from math import gcd
from fractions import Fraction
from dataclasses import dataclass
from selector.perturb import _integer_form, _G, _multiply, _adjoint

def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))

def _block(U,axis):
    def entry(row,k):
        if axis==2: return row[k] if k<4 else -row[k]
        if axis==0: return row[k^4]
        return row[k^4]*_G(0,1 if k<4 else -1)
    return _multiply([[entry(row,j) for j in range(8)] for row in U],_adjoint(U))

@dataclass
class Frame:
    e: tuple
    h0: tuple
    h1: tuple
    H: list
    K: list
    scale: int
    def axis(self,pair,spin):
        a,b=pair
        u,v=spin
        return tuple(a*((u*u+v*v)*i)+b*((u*u-v*v)*j+(u*v)*k)
                     for i,j,k in zip(self.e,self.h0,self.h1))

def frame(V):
    U,_=_integer_form(V)
    obs=[_block(U,i) for i in range(3)]
    tx=tuple(2*sum(M[i+4][i][0] for i in range(4)) for M in obs)
    tz=tuple(sum(M[i][i][0]-M[i+4][i+4][0] for i in range(4)) for M in obs)
    e=cross(tx,tz)
    if not e[1]: raise ValueError('frame requires the nonzero XZ minor')
    h=(tz[2],0,-tz[0],2*tx[2],0,-2*tx[0])
    e=tuple(z//gcd(*e) for z in e)
    h=tuple(z//gcd(*h) for z in h)
    gap=max(map(abs,e)).bit_length()-max(map(abs,h)).bit_length()
    e=tuple(z<<max(0,-gap) for z in e)
    h=tuple(z<<max(0,gap) for z in h)
    # Rows (1,y),(-y,1). x=e(1+y²)+t[h0(1-y²)+h1*y].
    def entry(i,j,kblock):
        arr=[[_G() for _ in range(5)] for _ in range(2)]
        for k,M in enumerate(obs):
            A,C,D,J=M[i][j],M[i][j+4],M[i+4][j],M[i+4][j+4]
            m=(D,J-A,-C) if kblock else (A,C+D,J)
            for r,c in enumerate(((e[k],0,e[k]),(h[k],h[k+3],-h[k]))):
                for l,a in enumerate(m):
                    for n,b in enumerate(c):
                        arr[r][l+n]+=a*b
        return arr
    H,K=([[entry(i,j,off) for j in range(4)] for i in range(4)] for off in (False,True))
    g=gcd(*(n for M in (H,K) for row in M for cell in row for r in cell for z in r for n in z))
    for M in (H,K):
        for row in M:
            for cell in row:
                for r in cell:
                    r[:]=[z//g for z in r]
    scale=max(abs(n) for M in (H,K) for row in M for cell in row for r in cell for z in r for n in z)
    return Frame(e,h[:3],h[3:],H,K,1<<scale.bit_length())

def blocks(f,t,y,scale=lambda x:x):
    def cell(z):
        def component(k):
            def row(r):
                a,b,c,d,e=(scale(v[k]) for v in r)
                return a+y*(b+y*(c+y*(d+y*e)))
            return row(z[0])+t*row(z[1])
        return (component(0),component(1))
    return tuple([[cell(z) for z in row] for row in M] for M in (f.H,f.K))

def conj(a): return (a[0],-a[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def csum(xs):
    xs=list(xs)
    return sum(x[0] for x in xs),sum(x[1] for x in xs)
def adj(A): return [[conj(z) for z in row] for row in zip(*A)]
def prod(A,B):
    cols=list(zip(*B))
    return [[csum(mul(a,b) for a,b in zip(r,c)) for c in cols] for r in A]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def moment(H):
    H2=prod(H,H)
    return sum(dot(z,w) for r,s in zip(H,H2) for z,w in zip(r,s))
def polar(K):
    D=prod(adj(K),K)
    d=sum(D[i][i][0] for i in range(4))
    Q=2*d*d-4*sum(dot(z,z) for row in D for z in row) # 16q
    L0=prod(K,[[(2*d*int(i==j)-4*a,-4*b) for j,(a,b) in enumerate(row)] for i,row in enumerate(D)])
    return Q,L0

# Nonzeros of i(Y tensor Y)(I tensor sigma_j), indexed as row -> (col, unit).
def _E(j):
    out=[]
    for r in range(4):
        k=r^3
        s=-1 if r in (0,3) else 1
        if j==0: out.append((k^1,(0,s)))
        if j==1: out.append((k^1,(s if k%2==0 else -s,0)))
        if j==2: out.append((k,(0,s if k%2==0 else -s)))
    return out
E=[_E(j) for j in range(3)]
def marker(X):
    # Build 2N. Only six independent entries of X^T E_i X are needed.
    N=[]
    for ei in E:
        M={(a,b):csum(mul(mul(X[r][a],X[k][b]),s) for r,(k,s) in enumerate(ei))
           for a in range(4) for b in range(a+1,4)}
        N.append([csum(mul(M[a,b],conj(s)) for a,(b,s) in enumerate(ej) if a<b)
                  for ej in E])
    def g(i,j):
        return sum(dot(N[i][k],N[j][k])-dot(N[k][i],N[k][j]) for k in range(3))
    a,b,c,d,e,h=g(0,0),g(0,1),g(0,2),g(1,1),g(1,2),g(2,2)
    return a*(d*h-e*e)-b*(b*h-e*c)+c*(b*e-c*d)

def equations(H,K,sqrt):
    Q,L0=polar(K)
    r=sqrt(Q)
    L=[[add(z,(r*w[0],r*w[1])) for z,w in zip(a,b)] for a,b in zip(L0,K)]
    return moment(H),marker(L),Q

class Rad:
    """a+b*R in the rank-two algebra R²=Q."""
    __slots__=('a','b','Q')
    def __init__(self,a,b,Q):
        self.a,self.b,self.Q=a,b,Q
    def __neg__(self): return Rad(-self.a,-self.b,self.Q)
    def __add__(self,y):
        if isinstance(y,Rad): return Rad(self.a+y.a,self.b+y.b,self.Q)
        return Rad(self.a+y,self.b,self.Q)
    __radd__=__add__
    def __sub__(self,y): return self+(-y)
    def __mul__(self,y):
        if isinstance(y,Rad):
            return Rad(self.a*y.a+self.Q*(self.b*y.b),self.a*y.b+self.b*y.a,self.Q)
        return Rad(self.a*y,self.b*y,self.Q)
    __rmul__=__mul__

def polys(f):
    from author_qis._flint_ctypes import PolynomialRing_fmpz_mpoly
    ring=PolynomialRing_fmpz_mpoly(2)
    t,y=ring.gens()
    from selector.fibers import _integer
    H,K=blocks(f,t,y,lambda x:ring(_integer(x)))
    if not sum(H[i][i][0] for i in range(4)).is_zero():
        raise ArithmeticError("tr H not identically zero")
    Q,L0=polar(K)
    L=[[tuple(Rad(a,b,Q) for a,b in zip(z,w)) for z,w in zip(l,k)] for l,k in zip(L0,K)]
    F=marker(L)
    return {'B':moment(H),'P0':F.a,'P1':F.b,'q':Q,'Z':F.a*F.a-Q*(F.b*F.b)}

def coefficients(p,degree):
    """Read FLINT 3.6 two-variable terms. Dimensions enforce homogeneous degrees."""
    import ctypes as ct
    from author_qis._flint_ctypes import libgr, ZZ
    ctx=ct.c_void_p(libgr.gr_ctx_data_as_ptr(p.parent()._ref))
    exp=(ct.c_ulong*2)()
    from selector.projection import _get_str, _free
    c=ZZ(0)
    out=[[0]*(4*degree+1) for _ in range(degree+1)]
    for i in range(p._data.length):
        libgr.fmpz_mpoly_get_term_exp_ui(exp,p._ref,i,ctx)
        libgr.fmpz_mpoly_get_term_coeff_fmpz(c._ref,p._ref,i,ctx)
        raw=_get_str(None,16,c._ref)
        try:
            out[exp[0]][exp[1]]=int(ct.string_at(raw),16)
        finally:
            _free(raw)
    return out

def build(f):
    degrees={'B':3,'P0':36,'P1':34,'q':4,'Z':72}
    return {k:coefficients(p,degrees[k]) for k,p in polys(f).items()}

def from_target(target):
    from research_qis.certify import decode_matrix
    r,i,d=decode_matrix(target)
    return [[(Fraction(a,d),Fraction(b,d)) for a,b in zip(l,m)] for l,m in zip(r,i)]
