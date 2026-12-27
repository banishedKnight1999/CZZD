"""Scalar Newton proposals along the repeatedly solved moment cubic."""
from r4 import *
def projected(f,big,p):
    prec=8*p+690
    s=1<<prec
    depth=p+83
    d=1<<depth
    cache={}
    for k in (1,5,3,7,2,6,4,8):
        for iy in (False,True):
            y0=k*(d//8)
            chart=tape._chart(f,False,iy)
            def seeds(y):
                return list(tape.prepass._seeds(tape.cubic(chart,y,d),s,depth))
            for t,it in seeds(y0):
                y=y0
                for _ in range(28):
                    key=it,iy
                    if key not in cache:
                        m=tape._chart(f,it,iy)
                        cache[key]=tape.encode(v for x in map(lambda r:tape.shifts(r,tape.scale(m,prec)),tape.terms(m)) for v in(x,0,0))
                    w=y*(s//d)
                    inp=tape.encode((t,s,0,w,0,s,0,0,0))+b' '+cache[key]
                    b,bt,bw,g,gt,gw=tape.run('point',0,prec,inp)
                    det=bt*gw-bw*gt
                    if not det:break
                    dy=((bt*g-gt*b)*d)//det
                    if abs(dy)<16:
                        print('proposal',k,iy,_,float(F(y,d)),flush=True)
                        yield (t*big//s,y*big//d,(it,iy))
                        break
                    y-=dy
                    if not 0<y<2*d:break
                    curr=seeds(y)
                    if not curr:break
                    def distance(pair):
                        u,it2=pair
                        return abs(t-u) if it2==it else abs(s*s-t*u)//s
                    t,it=min(curr,key=distance)
