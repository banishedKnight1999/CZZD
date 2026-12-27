"""Persistent single-worker interval recovery. Fixed dyadic scale per process.

Unchanged symbolic identities, CSD, cubic selection and QIS63 verifier.
Use a separate subprocess for any call at another scale to avoid mixing
dyadic constants. Designed for process-based, single-thread workloads.
"""
from fractions import Fraction
from time import perf_counter
from math import lcm, isqrt
import ctypes as ct
import os, sys
from pathlib import Path
from selector import worker63
from codec63 import verify
from qis_v2 import validate

HERE=Path(__file__).resolve().parent
native=ct.CDLL(str(HERE/'det8.so')).det8
native.argtypes=[ct.POINTER(ct.c_char_p),ct.c_char_p,ct.c_char_p,ct.c_size_t]
native.restype=ct.c_int

def determinant(a):
    if len(a)!=8 or any(len(row)!=8 for row in a):raise ValueError('determinant shape')
    data=[format(v,'x').encode() for row in a for x,y in row for v in (x,y)]
    cap=8*max(map(len,data))+24
    r,s=ct.create_string_buffer(cap),ct.create_string_buffer(cap)
    if native((ct.c_char_p*128)(*data),r,s,cap):
        raise ArithmeticError('Gaussian determinant failed')
    return int(r.value,16),int(s.value,16)

def su8(cols,d):
    if len(cols)!=8 or any(len(col)!=8 for col in cols):raise ValueError('SU(8) shape')
    d2=d*d
    for j,col in enumerate(cols):
        for i in range(j+1):
            r,s=0,0
            for (a,b),(v,w) in zip(cols[i],col):
                r+=a*v+b*w
                s+=a*w-b*v
            if (r,s)!=(d2*(i==j),0):raise ValueError('Zero-radius target is not unitary')
    # The determinant of the transpose is the same determinant.
    if determinant(cols)!=(d**8,0):raise ValueError('Zero-radius target determinant differs from one')

_BITS=None
def install(bits):
    global _BITS
    if _BITS is not None:return bits==_BITS
    if 'balls' in sys.modules:return False
    root=worker63._ROOT/'proposal'
    sys.path.extend([str(root/'backend'),str(root)])
    old=os.environ.get('SU8_BITS')
    os.environ['SU8_BITS']=str(bits)
    try:
        import balls
        import r4core
    finally:
        if old is None:os.environ.pop('SU8_BITS',None)
        else:os.environ['SU8_BITS']=old
    if balls.BITS != bits or r4core.BITS!=bits or r4core.S!=(1<<bits):
        raise RuntimeError('inconsistent recovery precision')
    for name in ('q','c','Unresolved','sqrt','_raw'):
        setattr(balls,name,getattr(r4core,name))
    balls.I=balls.c(0,1)
    balls.I2=balls.eye(2)
    balls.X=balls.mat([[0,1],[1,0]])
    balls.Y=balls.mat([[0,-balls.I],[balls.I,0]])
    balls.Z=balls.diag([1,-1])
    balls.P=(balls.X,balls.Y,balls.Z)
    import su8_certify_fast
    su8_certify_fast._det=determinant
    import encode63
    encode63.rounded_coordinate=rounded_coordinate
    _BITS=bits
    return True

def compile_box(target,epsilon,V,x,y,radius=0,*,working_bits=None):
    start=perf_counter()
    p=validate(target,epsilon,radius)
    bits=max(1024,8*p+768) if working_bits is None else working_bits
    if type(bits) is not int or bits<p+24:raise ValueError('invalid recovery precision')
    if not install(bits):
        return worker63.compile_box(target,epsilon,V,x,y,radius,working_bits=bits)
    if len(V)!=8 or any(len(row)!=8 for row in V):raise ValueError('unitary shape')
    def vector(vals,n):
        v=tuple(map(Fraction,vals))
        if len(v)!=n or not any(v):raise ValueError('direction')
        scale=max(map(abs,v))
        return [a/scale for a in v]
    d=lcm(*(z.denominator for row in V for a in row for z in a))
    raw=[[(u.numerator*(d//u.denominator),v.numerator*(d//v.denominator)) for u,v in row] for row in V]
    sel=worker63._selected_csd(raw,d,vector(x,3),vector(y,2))
    info=dict(working_bits=bits,csd_count=1,rounding='single_grid_midpoint_directions')
    blob=worker63._recover(sel,p,info)
    report=verify(blob,target,epsilon,radius)
    if not report['passed']:raise ArithmeticError('recovery packet rejected')
    report.update(route='finite_axes_checked_word',elapsed_s=perf_counter()-start,**info)
    return blob,report

def rounded_coordinate(x,m,d,n):
    """Round n*x/(sqrt(d)+m) exactly, ties away from zero.

    The large gauge directions can have thousands of bits. Use only the
    leading bits of the norm to identify two adjacent candidates. Compare
    the original integers at their half-grid threshold.
    """
    if not x:return 0
    if not (m>=0 and d>=x*x+m*m and n>0):raise ValueError('invalid direction')
    shift=max(0,(d.bit_length()-1)//2-n.bit_length()-1)
    k=(isqrt(d>>(2*shift))<<shift)+m
    u=n*abs(x)
    # Since k <= sqrt(d)+m < k+2**shift, the estimate u/k is an
    # overestimate by strictly less than u*2**shift / k**2.
    if u<<shift>k*k:
        from packet import rounded_coordinate as slow
        return slow(x,m,d,n)
    j=(2*u+k)//(2*k)
    if j:
        q=2*j-1
        left=2*u-q*m
        if left<0 or left*left<q*q*d:j-=1
    if not 0<=j<=n:raise ArithmeticError('coordinate range')
    return -j if x<0 else j
