"""QIS66 v1. External p, big endian, high padding zero.
One sign, then 66 fields of p+10 bits each. Positive scales are implicit.
"""
from math import isqrt, gcd
from author_qis.integer_io import number_text
from research_qis.certify import _sphere

ID=(1,0,0,0)
G=(1,-1,-1,1)
GI=(1,1,1,-1)
SKIP={(3,1),(7,0)}  # 1-based layer and 0-based edge


def require(ok,message):
    if not ok:
        raise ValueError(message)


def cost(p):
    require(type(p) is int and p>=1,"positive integer p required")
    bits=1+66*(p+10)
    return dict(p=p, query_bits=p+37, coordinate_bits=p+10, payload_bits=bits,
                payload_bytes=(bits+7)//8, max_A=8, max_K=9, edge_slots=22,
                output_cuts=p+39, input_cuts=p+24, fresh_tables=p+40,
                candidate_cells=72*(p+40), marker_bound=3*(p+40)+p+25)


def mul(q,r):
    a,x,y,z=q
    b,u,v,w=r
    return (a*b-x*u-y*v-z*w, a*u+b*x-y*w+z*v,
            a*v+b*y-z*u+x*w, a*w+b*z-x*v+y*u)


def diag(z):
    a,_,_,b=z
    return (a,0,0,b) if (a or b) else ID


def rounded_coordinate(x,m,d,n):
    """Nearest n*x/(sqrt(d)+m), ties away from zero. d is a squared norm."""
    if not x:
        return 0
    u=n*abs(x)
    den=d-m*m
    j=(isqrt(u*u*d)-u*m)//den
    left=2*u-(2*j+1)*m
    if left>=0 and left*left>=(2*j+1)**2*d:
        j+=1
    require(j<=n,"chart range exceeded")
    return -j if x<0 else j


def field_values(w,p):
    return _field_values(w,(1<<(p+9))-1)


def _field_values(w,n):
    """Shared exact gauge and chart calculation for a positive grid scale n."""
    sign=0
    ks=w["local_layers"]
    edges=w["interaction_layers"]
    if len(edges)==0:
        require(len(ks)==1 and len(ks[0])==3,"invalid scalar")
        for g in ks[0]:
            (a,x,y,z),_= _sphere(g,4)
            require(not (x or y or z),"scalar code requires scalar inputs")
            sign^=int(a<0)
        return sign,[-n-1]+[0]*65
    require(len(edges)==8 and len(ks)==9 and all(len(k)==3 for k in ks),
            "need eight A and nine K layers")
    k=[[tuple(_sphere(v,4)[0]) for v in layer] for layer in ks]
    directions = []
    for j, layer in enumerate(edges, 1):
        require(len(layer)==3, "invalid edge count")
        for l, v in enumerate(layer):
            xy, d = _sphere(v, 2)
            if (j,l) in SKIP:
                require(tuple(xy)==(d,0), "nonzero omitted edge")
            else:
                directions.append(xy)
    return _direction_fields(k, directions, n)


def _direction_fields(k, directions, n):
    """Gauge positive projective representatives before the only grid rounding.

    Each integer vector represents its normalization by its positive norm.
    Quaternion products and diagonal extraction respect this equivalence.
    """
    require(len(k)==9 and all(len(r)==3 for r in k) and len(directions)==22,
            "incorrect QIS66 direction counts")
    sign=0
    out=[]
    def push(v):
        nonlocal sign
        d=sum(x*x for x in v)
        require(d>0,"zero direction")
        if v[0]<0:
            sign^=1
            v=tuple(-x for x in v)
        out.extend(rounded_coordinate(x,v[0],d,n) for x in v[1:])
    for j in (1,2,4,6,7):
        a,x,y,z=k[j][0]
        require(a>0 and not (x or y or z),"unexpected internal control")
    # Both transports are exactly diagonal on the unrounded word.
    # On an encoded word take normalized diagonal projections.
    right=mul(GI,k[3][0])
    left=mul(k[5][0],GI)
    for v in (right,left):
        require(v[0] or v[3],"missing diagonal part")
    push(mul(diag(right),k[0][0]))
    push(mul(k[8][0],diag(left)))
    for wire in (1,2):
        carry=ID
        for j in range(8):
            v=mul(k[j][wire],carry)
            carry=diag(v)
            a,_,_,z=carry
            h=mul((a,0,0,-z),v)
            require(h[3]==0,"gauge identity failed")
            push(h[:3])
        push(mul(k[8][wire],carry))
    for xy in directions:
        push(xy)
    require(len(out)==66,"wrong parameter count")
    return sign,out


def pack(word,p):
    return _encode(*field_values(word,p),p)


def _encode(sign,fields,p):
    return _encode_payload(sign,fields,cost(p)['coordinate_bits'])


def _encode_payload(sign,fields,width):
    require(len(fields)==66,"wrong field count")
    acc=sign
    for t in fields:
        acc=(acc<<width)|(t & ((1<<width)-1))
    return acc.to_bytes((1+66*width+7)//8,'big')


def unpack(blob,p):
    w=cost(p)['coordinate_bits']
    return _decode_fields(*_parse_payload(blob,w),w)


def _parse_payload(blob,w):
    bits=1+66*w
    require(len(blob)==(bits+7)//8,"incorrect byte count")
    acc=int.from_bytes(blob,'big')
    require(acc.bit_length()<=bits,"nonzero padding")
    neg=(acc>>(66*w))&1
    n=(1<<(w-1))-1
    fields=[]
    for i in range(65,-1,-1):
        v=(acc>>(w*i))&((1<<w)-1)
        fields.append(v-(1<<w) if v>n else v)
    if fields[0]==-n-1:
        require(not any(fields[1:]),"invalid scalar sentinel")
    else:
        require(min(fields)>=-n,"reserved field")
    return neg,fields


def _decode_fields(neg,fields,w):
    n=(1<<(w-1))-1
    sign=1-2*neg
    def record(v,d=1):
        g=gcd(*v,d)
        return {'numerators':[number_text(x//g) for x in v],'denominator':number_text(d//g)}
    if fields[0]==-n-1:
        return dict(local_layers=[[record((sign,0,0,0)),record(ID),record(ID)]],
                    interaction_layers=[])
    it=iter(fields)
    def read(length,scale=1,zero=False):
        t=[next(it) for _ in range(length)]
        s=sum(x*x for x in t)
        v=[n*n-s]+[2*n*x for x in t]+([0] if zero else [])
        return record([scale*x for x in v],n*n+s)
    ks=[[record(G,2) if j in (3,5) else record(ID),None,None] for j in range(9)]
    ks[0][0]=read(3,sign)
    ks[8][0]=read(3)
    for wire in (1,2):
        for j in range(8):
            ks[j][wire]=read(2,zero=True)
        ks[8][wire]=read(3)
    edges=[[record((1,0)) if (j,l) in SKIP else read(1)
            for l in range(3)] for j in range(1,9)]
    require(next(it,None) is None,"unused field")
    return dict(local_layers=ks,interaction_layers=edges)

def local_packets(target,p):
    """Two certified-on-replay options for a product of local gates.
    Slice matrices are proportional to the individual factors when separable.
    Retain integer numerators only. Failed separability causes no acceptance.
    """
    for sign,fields in _local_fields(target,(1<<(p+9))-1):
        yield _encode(sign,fields,p)


def _local_fields(target,n):
    from research_qis.certify import decode_matrix
    re,im,d=decode_matrix(target)
    if all(re[i][j]==re[0][0]*(i==j) and not im[i][j]
           for i in range(8) for j in range(8)):
        return
    r,c=max(((i,j) for i in range(8) for j in range(8)),
            key=lambda rc:re[rc[0]][rc[1]]**2+im[rc[0]][rc[1]]**2)
    parts=[]
    for bit in (4,2,1):
        i,j=r & ~bit,c & ~bit
        def block(m):
            return (m[i][j],m[i][j|bit],m[i|bit][j],m[i|bit][j|bit])
        a,b,u,v=block(re)
        e,f,g,h=block(im)
        # Twice the real and imaginary quaternion coefficient columns.
        qs=((a+v,f+g,b-u,e-h),(e+h,-b-u,f-g,v-a))
        part=max(qs,key=lambda z:sum(k*k for k in z))
        if not any(part):
            return
        parts.append(part)
    parts[0]=mul(mul(GI,GI),parts[0])
    def chart(vec):
        m=abs(vec[0])
        norm=sum(x*x for x in vec)
        return [rounded_coordinate(-x if vec[0]<0 else x,m,norm,n) for x in vec[1:]]
    fields=chart(parts[0])+[0]*3+[0]*16+chart(parts[1])+[0]*16+chart(parts[2])+[0]*22
    # A sign-swapped unit quaternion and the original specify opposite
    # matrices. Testing both signs keeps the phase of the target.
    for sign in (0,1):
        yield sign,fields

