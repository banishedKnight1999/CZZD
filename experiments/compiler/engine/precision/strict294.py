"""Certified degree-294 real-root isolation with ball evaluation of the exact projected polynomial."""
import os, sys, subprocess, math, time, itertools, json
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter as now
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here/i) for i in ('..','tex/certificate','elimination','selection_review','qis63')]
os.environ['SU8_SRC']=str(here/'qis63')
import proxy
import fast
import lift294 as lift
from selector import forms as fm, perturb as pe, isolate
from mpmath import mp
import codec63 as c, box63
mp.dps=110

def rational(num,d):
    return dict(real_numerators=[[a for a,b in row]for row in num],imag_numerators=[[b for a,b in row]for row in num],denominator=d)
def makeproxy(U,p):
    size=1<<(p+44)
    grid=[[tuple(int(mp.nint(z*size))for z in (U[i,j].real,U[i,j].imag)) for j in range(8)] for i in range(8)]
    N,d,signs=proxy.proxy(grid,p)
    exact=rational(N,d)
    return rational(grid,size),exact,pe._rational_form(N,d),signs

def nodes(f,V,prec):
    start=now()
    U=pe._integer_form(V)[0]
    print('spinor',now()-start,flush=True)

    uv=fast.grid();samples=[];tried=0
    while len(samples)<298:
        chart=list(itertools.islice(uv,298-len(samples)))
        if tried+len(chart)>442:raise ArithmeticError('unresolved denominators')
        tried+=len(chart)
        import tempfile
        with tempfile.TemporaryFile('w+') as data:
            data.write(' '.join(format(k,'x') for row in U for entry in row for k in entry)+'\n')
            for u,v in chart:
                data.write(' '.join(format(x,'x') for x in (*fast.values(f,u,v),u,v))+'\n')
            print('data',now()-start,data.tell(),flush=True)
            data.seek(0)
            out=subprocess.run([str(here/'normarb'),str(prec)],stdin=data,text=True,capture_output=True,check=True).stdout.splitlines()
        assert len(out)==len(chart)
        for (u,v),s in zip(chart,out):
            if s=='skip':continue
            l,h,e=[int(c,16)for c in s.split()]
            samples.append((v*v-u*u,u*v,l,h,e))
    return samples

def interpolate(samples):
    # Exact integer tree, with l1 norm bounding uncertainty in coefficient vector
    grid=samples[:295]
    det=[math.prod(c*x-z*b for j,(z,c,*_) in enumerate(grid) if j!=i)
            for i,(x,b,*_) in enumerate(grid)]
    # Choosing a shared power of two, then rounding after division, avoids
    # huge common denominators. At most 1 unit lost everywhere.
    unit=min(e-abs(k).bit_length() for (_,_,l,h,e),k in zip(grid,det))-32
    def weight(i):
        x,b,l,h,e=grid[i];k=det[i]
        if k<0:l,h,k=-h,-l,-k
        return (l<<(e-unit))//k,-((-h<<(e-unit))//k)
    def tree(a,b):
        if b-a==1:
            x,y,*_=grid[a]
            l,h=weight(a)
            return fast._Poly([l]),fast._Poly([-x,y]),h-l,abs(x)+abs(y)
        j=(a+b)//2
        l,dl,el,wl=tree(a,j); r,dr,er,wr=tree(j,b)
        return l*dr+r*dl,dl*dr,el*wr+er*wl,wl*wr
    poly,_,err,_=tree(0,295)
    coeff=poly.coeffs();assert len(coeff)==295
    for x,y,l,h,e in samples[295:]:
        t=fast.eval_hom(coeff,y,x)
        q=err*max(abs(x),y)**294
        assert (t-q) <= h<<(e-unit) and (t+q)>= l<<(e-unit)
    shift=max(0,err.bit_length())
    # Each scaled coefficient is within [-1,+2] of shifted floor.
    alpha=[a>>shift for a in coeff]
    b=max(abs(a).bit_length() for a in alpha)
    print('certified coefficient scale',b,flush=True)
    return alpha

def test():
    from targets import mp_target
    tag,p,bits=map(int,sys.argv[1:])
    U=mp_target(tag,dps=100)
    t=now()
    r,u,V,sg=makeproxy(U,p)
    f=fm.frame(V)
    print('set',now()-t, f.scale.bit_length())
    sm=nodes(f,V,bits)
    print('samples',now()-t,flush=True)
    psi=interpolate(sm)
    print('done',now()-t,flush=True)
    Path(f'test{tag}_{p}.log').write_text('\n'.join(hex(x) for x in psi))
if __name__=='__main__':test()
