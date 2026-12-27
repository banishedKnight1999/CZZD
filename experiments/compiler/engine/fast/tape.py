"""Produce dimension-specific straight-line operations directly from the audited algebra."""
import ctypes as ct
from pathlib import Path
from functools import lru_cache
from types import SimpleNamespace
from fractions import Fraction as F
from selector import forms as fm,prepass
from selector.lift import _Unresolved,_certify,_chart,_ratio
import lift294
lib=ct.CDLL(str(Path(__file__).with_name('dyad.so')))
P,I,B=ct.POINTER(ct.c_int),ct.c_int,ct.c_char_p
lib.iterate.argtypes=[P,I,I,I,B,P,I,I]
lib.run.argtypes=[P,I,I,I,I,B,P,I]
lib.run.restype=lib.iterate.restype=B
def ints(xx):return (I*len(xx))(*xx)
def emit(code,rows,zero):
    def node(op,a,b):
        i=rows+len(code)//3;code.extend((op,a,b));return X(i)
    class X:
        __slots__=('i',)
        def __init__(s,i):s.i=i
        def __neg__(s):return s*(-1)
        def __add__(s,o):
            if type(o)==int:
                if o==0:return s
                raise TypeError(o)
            if type(o)!=X:return NotImplemented
            if o.i==zero:return s
            if s.i==zero:return o
            return node(1,s.i,o.i)
        __radd__=__add__
        def __sub__(s,o): return s+-o
        def __mul__(s,o):
            if type(o)==int:
                if o==0:return X(zero)
                if o==1:return s
                return node(4,s.i,o)
            if type(o)!=X:return NotImplemented
            if s.i==zero or o.i==zero:return X(zero)
            return node(3,s.i,o.i)
        __rmul__=__mul__
        def __truediv__(s,o):return node(5,s.i,o.i)
        def sqrt(s):return node(6,s.i,0)
    return X
def terms(f):
    return (x for m in (f.H,f.K) for row in m for cell in row for c in cell for z in c for x in z)
def mats(g):
    def m():return [[[[tuple(g()for _ in range(2))for _ in range(5)]for _ in range(2)]for _ in range(4)]for _ in range(4)]
    return SimpleNamespace(H=m(),K=m())
@lru_cache(None)
def tape(kind):
    n={'cubic':67,'certify':645}.get(kind,643)
    code=[]
    X=emit(code,n,2)
    z=X(2)
    if kind=='cubic':
        it=iter(X(i)for i in range(3,n))
        H=[[[tuple(next(it)for _ in range(2))for _ in range(2)]for _ in range(4)]for _ in range(4)]
        def mom(a,b):return fm.moment([[(a*x+b*v,a*y+b*w)for (x,y),(v,w) in rr] for rr in H])
        outs=mom(1,0),mom(0,1),mom(1,1),mom(1,-1)
        return ints(code),len(code)//3,n,ints([v.i for v in outs])
    f=mats(iter(X(i)for i in range(3,643)).__next__)
    if kind=='blocks':
        H,K=fm.blocks(f,X(0),X(1))
        outs=tuple(x for M in (H,K)for r in M for z in r for x in z)
    elif kind=='certify':
        H,K=fm.blocks(f,X(0),X(1))
        def mul(M,h):return [[(a*h,b*h)for a,b in row]for row in M]
        outs=fm.equations(mul(H,X(643)),mul(K,X(644)),lambda x:x.sqrt())
    elif kind=='point':
        H,K=fm.blocks(f,X(0),X(1))
        outs=fm.equations(H,K,lambda x:x.sqrt())[:2]
    else:
        t=X(0);two=X(1)
        def part(cell,index,k):
            a,b,c,d,e=[v[k]for v in cell[index]]
            return a+t*(b+t*(c+t*(d+t*e)))
        def block(mat,index):return [[tuple(part(cell,index,k)for k in(0,1))for cell in row]for row in mat]
        H,G=block(f.H,0),block(f.H,1)
        def pm(s):return fm.moment([[fm.add(a,(s*b[0],s*b[1]))for a,b in zip(rr,ss)]for rr,ss in zip(H,G)])
        b0,b3,p,m=fm.moment(H),fm.moment(G),pm(1),pm(-1)
        b1,b2=(p-m)/two-b3,(p+m)/two-b0
        _,C=lift294.arithmetic(10)
        C.modulus=[-a/b3 for a in (b2,b1,b0)]
        M,N=block(f.K,0),block(f.K,1)
        K=[[tuple(C(a,b,z)for a,b in zip(x,y))for x,y in zip(r,g)]for r,g in zip(M,N)]
        q,L0=fm.polar(K)
        L=[[tuple(fm.Rad(a,b,q)for a,b in zip(x,y))for x,y in zip(l,k)]for l,k in zip(L0,K)]
        F0=fm.marker(L)
        A=F0.a*F0.a-q*(F0.b*F0.b)
        if kind=='norm':
            tr=sum(fm.dot(k,k) for row in K for k in row)
            outs=b3,q.norm(),(tr*tr-q).norm(),A.norm()
        else:
            v=A.adj()
            def row(X):return sum(a*b for a,b in zip(v,X.coeff()))
            r=-row(F0.a)/row(F0.b)
            outs=b3,q.norm(),v[1]/v[0],r
    return ints(code),len(code)//3,n,ints([v.i for v in outs])
def scale(f,prec):
    e=f.scale.bit_length()-1
    assert f.scale==(1<<e)
    return e-prec
def shifts(x,k):return x>>k if k>=0 else x<<-k
def newtonparams(f,prec):
    k=scale(f,prec)
    return ('0 '+' '.join(format(shifts(x,k),'x')for x in terms(f))).encode()
def candidates(f,bits):
    search,restore=prepass._condition(f)
    guarded=restore is not None and bits>320
    precision=(3 if guarded else 2)*bits+128
    S=1<<precision
    e=bits+(bits//2 if guarded else 48)
    radius=S>>e
    steps={};seen=set()
    ops,count,n,outs=tape('point')
    for seed,(t,w,inverse) in enumerate(selections(search,S),1):
        if inverse not in steps:steps[inverse]=newtonparams(_chart(search,*inverse),precision)
        args=f'{t:x} {w:x} '.encode()+steps[inverse]
        ans=lib.iterate(ops,count,n,precision,args,outs,prepass._MAX_UPDATES,e)
        if ans.startswith(b'!'):continue
        t,w,update=ans.split()
        t,w,update=int(t,16),int(w,16),int(update)
        if restore is not None:t,inverse=restore(t,w,S,inverse)
        key=(inverse,round(F(t,radius)),round(F(w,radius)))
        if key in seen:continue
        def z(k):
            r=F(k*k-S*S,S*k)
            return -r if inverse[1] else r
        lo,hi=sorted((z(w-radius),z(w+radius)))
        try:x,spin=contraction(f,lo,hi,bits,precision,(t,w),radius,inverse)
        except _Unresolved:continue
        seen.add(key)
        yield x,spin,dict(method='dyadic_krawczyk',bits=bits,working_bits=precision,point=[hex(t),hex(w)],radius=hex(radius),reciprocal=list(inverse),z_interval=[_ratio(lo),_ratio(hi)],source='prepass',seed=seed,updates=update,sheared=restore is not None)
def encode(iterable):
    return ' '.join(format(v,'x')for v in iterable).encode()
def run(kind,mode,work,inp):
    ops,count,n,outs=tape(kind)
    ans=lib.run(ops,count,n,mode,work,inp,outs,len(outs))
    if ans.startswith(b'!'):raise lift294.Unresolved(ans[1:].decode())
    return list(int(e,16)for e in ans.split())
def data(f,work):
    k=scale(f,work)
    return [(shifts(x,k),-shifts(-x,k)) for x in terms(f)]
def univariate(coeffs,t,work,kind,derivative):
    d=1<<work
    def values():
        yield t.lo;yield t.hi
        if derivative:yield d;yield d
        for a,b in [(2*d,2*d),(0,0),*coeffs]:
            yield a;yield b
            if derivative:yield 0;yield 0
    v=run(kind,1+int(derivative),work,encode(values()))
    D,_=lift294.arithmetic(work)
    if derivative:return tuple(D(a,b)for a,b in zip(v[2::4],v[3::4])),tuple(D(a,b) for a,b in zip(v[::4],v[1::4]))
    return tuple(D(a,b) for a,b in zip(v[::2],v[1::2]))
def norm_eval(coeffs,interval,work,derivative):
    from math import floor,ceil
    D,_=lift294.arithmetic(work)
    d=1<<work
    t=D(floor(interval[0]*d),ceil(interval[1]*d))
    if t.lo<=0:raise lift294.Unresolved('spinor pole')
    raw=univariate(coeffs,t,work,'norm',derivative)
    vals=raw[1] if derivative else raw
    for a,r in zip(vals,('vanishing leading coefficient','Res(B,q)','Res(B,e)')):
        if not a.misses():raise lift294.Unresolved(r)
    if derivative:
        if not raw[0][-1].misses():raise lift294.Unresolved('norm derivative')
        return raw[0][-1].to_pair()
    return vals[-1].to_pair()
def evaluate(f,coeffs,zinterval,bits,work):
    from math import floor,ceil
    D,_=lift294.arithmetic(work)
    d=1<<work
    z=D(floor(zinterval[0]*d),ceil(zinterval[1]*d))
    w=(z*z+4).sqrt()
    t=(z+w)/2 if z.lo>=0 else 2/(w-z)
    b3,q,cin,r=univariate(coeffs,t,work,'lift',False)
    if not b3.misses():raise lift294.Unresolved('leading coefficient')
    if not q.misses():raise lift294.Unresolved('Res(B,q)')
    if not r.misses():raise lift294.Unresolved('radical sign')
    # Keep the original independent positive-branch consistency check.
    cin,r=D(cin.lo,cin.hi),D(r.lo,r.hi)
    if r.lo>0:
        k=scale(f,work)
        Ht,Kt=fm.blocks(f,cin,t,lambda a:D(shifts(a,k),-shifts(-a,k)))
        a,b,qr=fm.equations(Ht,Kt,lambda x:x.sqrt())
        if a.misses() or b.misses() or (r*r-qr).misses():raise ArithmeticError('positive branch inconsistency')

    result=dict(t=t.to_pair(),T=cin.to_pair(),c=(cin/w).to_pair())
    for a,b in result.values():
        if (b-a)*(1<<bits)>max(1,a,-b):raise lift294.Unresolved('width')
    return dict(z=zinterval,**result,scaled_radical=r.to_pair(),positive=r.lo>0,work=work)
def verify(f,w,bits,*,max_work=6144):
    from math import floor,ceil
    s=1<<w['working_bits']
    t,h=int(w['point'][1],16),int(w['radius'],16)
    if not (0<h<t):raise lift294.Unresolved('invalid interval')
    pair=F(t-h,s),F(t+h,s)
    if w['reciprocal'][1]:pair=1/pair[1],1/pair[0]
    work=max(512,bits+320,w['bits']+224)
    last=''
    while work<=max_work:
        try:
            c=data(f,work)
            a,b=norm_eval(c,pair,work,True)
            mid=sum(pair)/2
            l,r=norm_eval(c,(mid,mid),work,False)
            q=l/a,l/b,r/a,r/b
            lo,hi=mid-max(q),mid-min(q)
            if not pair[0]<lo<=hi<pair[1]:raise lift294.Unresolved('interval Newton')
            R=1<<work
            narrow=F(floor(lo*R)-1,R),F(ceil(hi*R)+1,R)
            if not pair[0]<narrow[0]<narrow[1]<pair[1]:raise lift294.Unresolved('Newton rounding')
            result=evaluate(f,c,tuple(t-1/t for t in narrow),bits,work)
            if not result["positive"]:raise lift294.Unresolved("nonphysical branch")
            result.update(norm_derivative_sign=1 if a>0 else -1,isolating_t=pair,refined_t=narrow)
            return result
        except lift294.Unresolved as err:
            last=str(err)
            if last in ('norm derivative','nonphysical branch'):break
            work*=2
    raise lift294.Unresolved('local294: '+last)

def cubic(f,w,S):
    powers=[S**(4-i)*w**i for i in range(5)]
    a=[sum(q*z[k]for q,z in zip(powers,r))for line in f.H for cell in line for r in cell for k in (0,1)]
    b,c,p,m=run('cubic',3,0,encode([0,0,0]+a))
    return b,(p-m)//2-c,(p+m)//2-b,c
def selections(f,S):
    count=0
    for k in prepass._PROBES:
        for inv_y in ((True,False) if k<8 else (False,)):
            chart=_chart(f,False,inv_y)
            for t,inv_t in prepass._seeds(cubic(chart,k,8),S,24):
                yield t,k*(S//8),(inv_t,inv_y)
                count+=1
                if count==prepass._MAX_SEEDS:return

def contraction(f,lo,hi,bits,precision,point,radius,inverse):
    from selector.lift import _arithmetic,_linearization
    t,w=point
    S=1<<precision
    m=_chart(f,*inverse)
    balls=data(m,precision)
    raw=run('blocks',1,precision,encode(v for a,b in [(t,t),(w,w),(0,0),*balls]for v in(a,b)))
    def factor(a):
        h=max(abs((x+y)//2) for x,y in zip(a[::2],a[1::2]))
        return 1<<max(0,precision-h.bit_length()) if h else 1
    h,k=factor(raw[:64]),factor(raw[64:])
    B,J=_arithmetic(precision)
    packed=encode(v for a,b in [(0,0),*balls,(h*S,h*S),(k*S,k*S)] for v in(a,b,0,0,0,0))
    def evaluate(t,w,r):
        init=[t-r,t+r,S,S,0,0,w-r,w+r,0,0,S,S]
        try:raw=run('certify',4,precision,encode(init)+b' '+packed)
        except lift294.Unresolved as e:raise _Unresolved(str(e))
        return tuple(J(B(*raw[j:j+2]),B(*raw[j+2:j+4]),B(*raw[j+4:j+6]))for j in(0,6,12))
    if radius<=0 or radius<<bits>S or w<=radius:raise _Unresolved('invalid chart')
    def z(v):
        r=F(v*v-S*S,S*v)
        return -r if inverse[1] else r
    lower,upper=sorted((z(w-radius),z(w+radius)))
    if not lo<=lower<upper<=hi:raise _Unresolved('lift outside chart')
    b,g,adj,det=_linearization(evaluate,t,w)
    X,Y,_=evaluate(t,w,radius)
    for i,(r,s) in enumerate(adj):
        deviation=(b*r+g*s).bound()
        row=0
        for j,(h,k) in enumerate(((X.dt,Y.dt),(X.dw,Y.dw))):
            v=h*r+k*s
            center=det if i==j else 0
            row+=max(abs(center-v.l),abs(center-v.h))
        if S*deviation+radius*row>=abs(det)*radius:raise _Unresolved('contraction')
    def pair(a,inv):
        x=(F(1),F(a,S))
        return x[::-1] if inv else x
    spin=pair(w,inverse[1])
    return f.axis(pair(t,inverse[0]),spin),spin
