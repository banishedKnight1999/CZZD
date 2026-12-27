"""Stream real roots of interval-enclosed degree-294 projection in increasing order.
Every interval preceding a returned branch has been proved empty by Descartes,
or contains a unique real root rejected by the certified radical sign test.
"""
from strict294 import *
def increasing(psi,bits):
    n=len(psi)-1
    assert n==294 and all(abs(v)>2 for v in (psi[0],psi[-1],sum(psi),sum(((-1)**i)*a for i,a in enumerate(psi)))),"chart endpoint unresolved"
    weights=[math.comb(n,i)*2*(n+1) for i in range(n+1)]
    for sign,rec,forward in [(-1,True,True),(-1,False,False),(1,False,True),(1,True,False)]:
        a=isolate._chart(psi,sign,rec)
        evaluate=isolate._Signs(a)
        stack=[(0,0,isolate._controls(a))]
        while stack:
            j,d,g=stack.pop()
            if any(abs(x)<=weight+math.comb(n,i)*d for i,(x,weight) in enumerate(zip(g,weights))):
                raise ArithmeticError(('Unresolved Descartes coefficient',sign,rec,j,d))
            count=isolate._variations(g)
            if count==0:continue
            if count==1:
                pair=isolate._refine(evaluate,j,d,1 if g[0]>0 else -1,sign,rec,bits)
                if pair[0]==pair[1]: raise ArithmeticError("uncertain dyadic endpoint")
                yield pair
                continue
            l,r=isolate._split(g,True)
            children=[(2*j,d+1,l),(2*j+1,d+1,r)]
            stack.extend(children[::-1] if forward else children)
