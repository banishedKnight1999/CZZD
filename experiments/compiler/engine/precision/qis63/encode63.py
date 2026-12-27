"""Single-round emission from native K,A data. No QIS66 intermediate."""
from packet import mul,diag,ID,rounded_coordinate
from codec63 import pack,need
def from_directions(ks,edges,p):
    n=(1<<(p+8))-1;sign=1;fields=[]
    def push(v):
        nonlocal sign
        norm=sum(x*x for x in v)
        need(norm,'zero direction')
        if v[0]<0:sign=-sign;v=tuple(-t for t in v)
        fields.extend(rounded_coordinate(x,v[0],norm,n) for x in v[1:])
    push(ks[0][0])
    w,x,y,z=ks[8][0]
    a,b=max(((w,z),(y,-x)),key=lambda v:sum(t*t for t in v))
    push((a-b,a+b))
    push((w*a+z*b,y*a-x*b))
    for site,stop in [(1,8),(2,5)]:
        carry=ID
        for j in range(stop):
            v=mul(ks[j][site],carry)
            carry=diag(v)
            a,_,_,z=carry
            h=mul((a,0,0,-z),v)
            need(not h[3],'diagonal gauge')
            push(h[:3])
        push(mul(ks[stop][site],carry))
    for j in (6,7):
        w,x,y,z=ks[j][2]
        push((w,y))
    push(ks[8][2])
    for j,row in enumerate(edges,1):
        for k,xy in enumerate(row):
            if (j,k) not in ((3,1),(7,0),(6,0)):push(xy)
    return pack(p,sign,fields)

