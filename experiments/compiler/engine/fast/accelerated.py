"""Deterministic R4 local p-bit compiler, exact R3 branch policy and guards."""
import os,sys,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter as clock
root=Path(__file__).resolve().parents[1]
os.environ.setdefault('SU8_CLOSURE',str(root/'precision'))
sys.path[:0]=[str(root/'compiler'),str(root/'fast'),str(root/'recover'),str(root)]
from pipeline import make_target
import pipeline,lift294
import tape
from quickrecovery import compile_box
try:
    from rapidproxy import proxyframe
except ModuleNotFoundError:
    proxyframe=pipeline.proxyframe
if not __debug__:raise ValueError('Run with assertions enabled')
def recover(target,p=27,strict=True,plans=None,verbose=False):
    if not strict:raise ValueError('univariate verification is mandatory')
    start=clock()
    V,f,signs=proxyframe(target,p)
    eta=F(1,1<<p)
    radius=eta/(1<<37)
    errors=[];history=[];timings=dict(axis_s=0.,lift_s=0.,word_s=0.)
    proxy_s=clock()-start
    for bits,work in (plans or [(225,680),(480,1280),(720,1000),(1100,1460)]):
        count=0
        it=tape.candidates(f,bits)
        while True:
            t=clock()
            item=next(it,None)
            timings['axis_s']+=clock()-t
            if item is None:break
            _,_,w=item
            t=clock();stage='lift_s';row=None
            try:
                row=tape.verify(f,w,p+80)
                assert row['positive']
                y=(F(1),sum(row['t'])/2)
                x=f.axis((F(1),sum(row['T'])/2),y)
                timings[stage]+=clock()-t
                stage='word_s';t=clock()
                blob,info=compile_box(target,eta,V,x,y,radius,working_bits=work)
                assert F(info['bound'])<eta*F(294,1000) and info['right_degree']==3
                timings[stage]+=clock()-t
                return blob,dict(witness=w,report=info,signs=signs,strict=True,lift_work=row['work'],norm_derivative_sign=row['norm_derivative_sign'],previous_errors=errors,attempts=history,proxy_s=proxy_s,total_s=clock()-start,**timings)
            except (ArithmeticError,ValueError,lift294.Unresolved) as exc:
                timings[stage]+=clock()-t
                message=str(exc)[:200]
                errors.append(message)
                history.append(dict(bits=bits,seed=w['seed'],stage=stage,error=message))
                if verbose:print('unresolved',history[-1],flush=True)
                count+=1
                if (len(errors)>=4 if bits<720 else sum(h['bits']>=720 for h in history)>=4):break
    raise ArithmeticError('no usable root '+repr(errors[-4:]))
