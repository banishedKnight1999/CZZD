"""Exact Gaussian-integer R2 proxy plus primitive spinor frame (rapidproxy.cpp)."""
from pathlib import Path
from fractions import Fraction
import os,subprocess
import proxy
from selector.forms import Frame
from selector.perturb import _rational_form,_G
HERE=Path(__file__).resolve().parent
class Pow2(int):
    def __rfloordiv__(self,x):
        if type(x)is not int:return NotImplemented
        assert self==1<<(self.bit_length()-1)
        return x>>(self.bit_length()-1)
def proxyframe(target,p):
    if not __debug__:raise RuntimeError('No -O')
    N=[list(zip(r,s)) for r,s in zip(target['real_numerators'],target['imag_numerators'])]
    D=target['denominator']
    if type(p)!=int or p<1 or type(D)!=int or D<=0 or len(N)!=8 or any(len(z)!=8 for z in N):raise ValueError('input')
    scale=1<<(p+44);S=scale<<10
    grid=[[proxy.ZI(proxy.nearest_even(scale*a,D),proxy.nearest_even(scale*b,D))for a,b in row]for row in N]
    M,signs=proxy.chart(proxy.congruence(grid,S),S)
    txt=' '.join(format(x,'x')for x in [S,*[int(v>0)for v in signs],*[k for row in M for v in row for k in v]])
    buf=subprocess.run([str(HERE/'rapidproxy_gmp')],input=txt.encode(),stdout=subprocess.PIPE,check=True).stdout
    it=(int(x,16) for x in buf.split());d=next(it)
    assert 0<d<1<<(32*p+1792) and d%proxy.P
    num=[[proxy.ZI(next(it),next(it)) for j in range(8)]for i in range(8)]
    for i in range(8):
        for j in range(8):
            assert (num[i][j].residue(proxy.I)-d*192*proxy.V[i][j])%proxy.P==0
            assert (num[i][j].residue(-proxy.I)-d*247*proxy.Vc[i][j])%proxy.P==0
    delta=sum((a*D-r*d)**2+(b*D-s*d)**2 for row,rr in zip(num,N) for (a,b),(r,s) in zip(row,rr))
    assert delta<<(2*(p+13))<(d*D)**2
    e,h,k=(tuple(next(it) for j in range(3))for i in range(3))
    H,K=([[[[_G(next(it),next(it)) for j in range(5)] for r in range(2)]for b in range(4)]for a in range(4)]for _ in range(2))
    assert next(it,None)is None
    scale=max(abs(n) for A in (H,K)for row in A for v in row for a in v for z in a for n in z)
    return _rational_form(num,d),Frame(e,h,k,H,K,Pow2(1<<scale.bit_length())),signs
