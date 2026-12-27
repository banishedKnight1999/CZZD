"""8-layer, p-bit QIS63 structured algebraic recovery, with R2 proxy."""
import os,sys,math,json
from pathlib import Path
from time import perf_counter as clock
from fractions import Fraction as F
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
HERE=Path(__file__).resolve().parent
CLOSURE=Path(os.environ.get('SU8_CLOSURE',HERE.parents[1]/'SU8_Closure'))
if not (CLOSURE/'qis63').exists():
    CLOSURE=HERE.parent/'precision'
sys.path[:0]=[str(HERE),str(CLOSURE/'qis63'),str(CLOSURE/'selection_review'),str(HERE.parent/'recursive'),str(HERE.parent)]
import proxy
from selector.perturb import _rational_form
from selector.forms import frame
from selector import prepass
from selector.lift import replay
from selector.worker63 import compile_box
import codec63
import lift294
import mpmath as mp

def make_target(U,p):
    with mp.workprec(2*p+240):
        den=1<<(p+100)
        def parts(fun):
            return [[int(mp.nint(fun(U[i,j])*den)) for j in range(8)] for i in range(8)]
        return dict(real_numerators=parts(mp.re),imag_numerators=parts(mp.im),denominator=den)

def proxyframe(target,p):
    N=[list(zip(r,s)) for r,s in zip(target['real_numerators'],target['imag_numerators'])]
    D=target['denominator']
    num,d,signs=proxy.from_rational(N,D,p)
    delta2=sum((a*D-r*d)**2+(b*D-s*d)**2 for row,rr in zip(num,N) for (a,b),(r,s) in zip(row,rr))
    # add conservative 3*2^(-p-37) to exact Frobenius displacement
    assert delta2<<(2*(p+13)) < (d*D)**2
    V=_rational_form(num,d)
    f=frame(V);f.scale=Pow2(f.scale)
    return V,f,signs

def recover(target,p,strict=True,plans=None,verbose=False):
    started=clock()
    eta=F(1,1<<p);radius=eta/(1<<37)
    V,f,signs=proxyframe(target,p)
    t0=clock()
    if verbose: print('proxy',t0-started,flush=True)
    errors=[];failures=[]
    for bits,work,guard in (plans or [(max(400,p+330),1024,False),(max(750,p+650),2048,True)]):
        for x,y,w in prepass.candidates(f,bits):
            if replay(f,w)!=(x,y): raise ArithmeticError('Krawczyk box replay failed')
            t1=clock()
            if verbose: print('prepass',t1-t0,'seed',w['seed'],flush=True)
            try:
                if strict:
                    import local294
                    row=local294.verify(f,w,p+80)
                else:
                    pair=tuple(F(int(a,16),int(b,16)) for a,b in w['z_interval'])
                    row=lift294.evaluate(f,pair,p+80,2*bits+100)
                assert row['positive']
                mid=lambda q:(q[0]+q[1])/2
                y=(F(1),mid(row['t']))
                x=f.axis((F(1),mid(row['T'])),y)
                t2=clock()
                if verbose:print('lift',t2-t1,flush=True)
                blob,info=compile_box(target,eta,V,x,y,radius,working_bits=work)
                assert F(info['bound'])<eta*F(294,1000) and info['right_degree']==3
                t3=clock()
                if verbose: print('word',t3-t2,'total',t3-started,flush=True)
                return blob,dict(witness=w,report=info,signs=signs,strict=strict,lift_work=row["work"],norm_derivative_sign=row.get("norm_derivative_sign"),
                                 previous_errors=errors,proxy_s=t0-started,axis_s=t1-t0,
                                 lift_s=t2-t1,word_s=t3-t2,total_s=t3-started)
            except (ArithmeticError,ValueError,lift294.Unresolved) as exc:
                errors.append(str(exc)[:200])
                if verbose: print('failure',errors[-1],flush=True)
                if len(errors)>=4:break
    raise ArithmeticError('no usable root '+repr(errors[-4:]))

class Pow2(int):
    """Exact optimization of repeated floor division by the dyadic scale."""
    def __rfloordiv__(self,x):
        if type(x) is not int:return NotImplemented
        assert self==1<<(self.bit_length()-1)
        return x>>(self.bit_length()-1)
