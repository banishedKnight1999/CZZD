from r4 import *
sys.path[:0]=[str(base/d) for d in ('near','ordered_fast','precision','recover')]
import recover,streamnodes
from strict294 import interpolate
def solve(R,p,bits):
    t=now()
    V,f,sg=accelerated.proxyframe(R,p)
    first=now()
    psi=interpolate(streamnodes.nodes(f,V,bits))
    print('projection',now()-first,flush=True)
    ax=now()
    x,y,wit,pair,prev,cell,dsign=recover.ordered(f,psi,max(550,4*p+380))
    print('axes',now()-ax,flush=True)
    check=now()
    adj=recover.adjcheck(f,wit,max(5700,(p+48)*76))
    print('adjugate',now()-check,adj,flush=True)
    comp=now()
    blob,info=quickrecovery.compile_box(R,F(1,1<<p),V,x,y,F(1,1<<(p+37)),working_bits=max(2240,22*p+1200))
    end=now()
    return blob, dict(witness=wit,previous=prev,adj=adj,report=info,signs=sg,total_s=end-t,proxy_s=first-t,projection_s=ax-first,axis_s=check-ax,lift_s=comp-check,word_s=end-comp,projection_bits=bits)
