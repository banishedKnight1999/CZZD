"""Unique-root brackets from interval-enclosed coefficients, in ascending order."""
import math
from strict294 import isolate,F
def increasing(psi,bits,cells=None):
    n=len(psi)-1
    assert n==294 and all(abs(v)>2 for v in (psi[0],psi[-1],sum(psi),sum(((-1)**i)*a for i,a in enumerate(psi)))),"chart endpoint unresolved"
    weights=[math.comb(n,i) for i in range(n+1)]
    for sign,rec,forward in [(-1,True,True),(-1,False,False),(1,False,True),(1,True,False)]:
        a=isolate._chart(psi,sign,rec)
        def evaluate(j,d):
            # x=j/2^d in [0,1]. A Horner pass costs at most 3 ulps per
            # coefficient (2 enclosure plus 1 product rounding).
            z=0
            for k in reversed(a):
                z=((z*j)>>d)+k
            if abs(z)<=3*(n+1):raise ArithmeticError("uncertified dyadic sign")
            return (1 if z>0 else -1)
        stack=[(0,0,isolate._controls(a))]
        while stack:
            j,d,g=stack.pop()
            if any(abs(x)<=weight*(2*(n+1)+d) for x,weight in zip(g,weights)):
                raise ArithmeticError(('Unresolved Descartes coefficient',sign,rec,j,d))
            count=isolate._variations(g)
            if count==0:continue
            if count==1:
                direction=1 if g[0]>0 else -1
                pair=isolate._refine(evaluate,j,d,direction,sign,rec,bits)
                if pair[0]==pair[1]: raise ArithmeticError("uncertain dyadic endpoint")
                if cells is not None:
                    left=F(j,1<<d);right=F(j+1,1<<d)
                    lo=(sign/left if left else None) if rec else sign*left
                    hi=sign/right if rec else sign*right
                    cells.append((lo,hi)if forward else(hi,lo))
                yield pair,(-direction if forward else direction)
                continue
            l,r=isolate._split(g,True)
            children=[(2*j,d+1,l),(2*j+1,d+1,r)]
            stack.extend(children[::-1] if forward else children)
