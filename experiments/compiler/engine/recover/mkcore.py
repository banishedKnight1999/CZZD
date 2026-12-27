"""Generate an accelerated implementation of the unchanged interval arithmetic.
The kernel preserves both integer endpoint values. Constant multipliers avoid
integer products and divisions. Callback code for spectral work stays in Python.
"""
from pathlib import Path
base=Path(__file__).resolve().parent.parent/'precision/qis63/proposal/backend/balls.py'
s=base.read_text()
s=s[:s.index('def vec(xs)')]
s=s.replace('def _raw(a,b):','cdef inline q raw(a,b):\n    cdef q v').replace('v=object.__new__(q)','v=q.__new__(q)')
s=s.replace('_raw(','raw(').replace('def _scalar(x):','cdef inline q _scalar(x):')
s=s.replace('class q:\n    __slots__=(\'lo\',\'hi\')','''cdef class q:
    cdef readonly object lo,hi''').replace('def __new__(cls,x=0,d=None):return _scalar(x if d is None else Fraction(x,d))','''def __init__(self,x=0,d=None):
        cdef q v=_scalar(x if d is None else Fraction(x,d))
        self.lo=v.lo
        self.hi=v.hi''')
s=s.replace('class c:\n    __slots__=(\'real\',\'imag\')','''cdef class c:
    cdef readonly q real,imag''')
s=s.replace('self.real=q(x);self.imag=q(y)','self.real=_scalar(x);self.imag=_scalar(y)')
s=s.replace('y=q(y);return raw(self.lo+y.lo,self.hi+y.hi)','return add(self,_scalar(y))')
s=s.replace('y=q(y);return raw(self.lo-y.hi,self.hi-y.lo)','return sub(self,_scalar(y))')
s=s.replace('''        y=q(y)
        a,b=prod(self.lo,self.hi,y.lo,y.hi)
        return raw(a>>BITS,-((-b)>>BITS))''','''        return mul(self,_scalar(y))''')
s=s.replace('return c(self.real*y.real-self.imag*y.imag,self.real*y.imag+self.imag*y.real)','return cmul(self,y)')
s=s.replace('return c(self.real+y.real,self.imag+y.imag)','return cadd(self,y)')
s=s.replace('    conj=conjugate','    def conj(self):return self.conjugate()')
s=s.replace('    __rmul__=__mul__','    def __rmul__(self,y):return self*y').replace('    __radd__=__add__','    def __radd__(self,y):return self+y')
s=s.replace('def prod(a,b,c,d):','cdef inline tuple prod(a,b,c,d):')
s=s.replace("S=1<<BITS","S=(<object>1)<<BITS\nNEG=-S")
s+="""
def _raw(a,b):return raw(a,b)
cdef inline q add(q a,q b):
    if a.lo==a.hi==0:return b
    if b.lo==b.hi==0:return a
    return raw(a.lo+b.lo,a.hi+b.hi)
cdef inline q sub(q a,q b):
    if b.lo==b.hi==0:return a
    return raw(a.lo-b.hi,a.hi-b.lo)
cdef inline q mul(q a,q b):
    if a.lo==a.hi:
        if a.lo==0:return a
        if a.lo==S:return b
        if a.lo==NEG:return raw(-b.hi,-b.lo)
    if b.lo==b.hi:
        if b.lo==0:return b
        if b.lo==S:return a
        if b.lo==NEG:return raw(-a.hi,-a.lo)
    l,h=prod(a.lo,a.hi,b.lo,b.hi)
    return raw(l>>BITS,-((-h)>>BITS))
cdef inline c mk(q x,q y):
    cdef c v=c.__new__(c)
    v.real=x
    v.imag=y
    return v
cdef inline c cmul(c a,c b):
    return mk(sub(mul(a.real,b.real),mul(a.imag,b.imag)),add(mul(a.real,b.imag),mul(a.imag,b.real)))
cdef inline c cadd(c a,c b):return mk(add(a.real,b.real),add(a.imag,b.imag))
"""
Path('r4core.pyx').write_text(s)
