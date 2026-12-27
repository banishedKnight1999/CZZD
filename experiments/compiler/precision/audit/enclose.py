"""Integer enclosures for ||W-U||_op / 2^-p via a small symmetric matrix.
The displayed estimate supplies two guesses only. Their validation is exact.
"""
from fractions import Fraction as F
from decimal import Decimal
import json,csv
from pathlib import Path
from check import root,grid_proof,inputs,codec63

def positive(A):
    """Sylvester's criterion by fraction-free elimination on a real symmetric matrix."""
    n=len(A)
    previous=1
    for k in range(n):
        pivot=A[k][k]
        if pivot<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                x,rem=divmod(pivot*A[i][j]-A[k][i]*A[k][j],previous)
                assert not rem
                A[i][j]=x
        previous=pivot
    return True

def check(path):
    obj=json.loads(path.read_text())
    row=obj['summary']
    tag,p=row['target'],row['p']
    packet=bytes.fromhex(obj['packet'])
    W,d=codec63.reconstruct(codec63.decode(packet))
    R=obj['target']
    den=1<<(p+100)
    assert R['denominator']==den
    if tag==504:
        radius=grid_proof(tag,R,p)
    else:
        C,N,_=inputs.exact_target(tag)
        regenerated,radius=inputs.rounded(C,N,p+100,r=p+200)
        assert regenerated==R
    # Matrix D = round(2^(p+100) W) - 2^(p+100) R. W stores columns.
    def component(k,field):
        M=[]
        for i in range(8):
            line=[]
            for j in range(8):
                x=W[j][i][k]*den
                q=(2*x+d)//(2*d)
                assert 2*abs(x-q*d)<=d
                line.append(q-R[field][i][j])
            M.append(line)
        return M
    A=component(0,'real_numerators')
    B=component(1,'imag_numerators')
    D=[a+[-x for x in b] for a,b in zip(A,B)]+[b+a for a,b in zip(A,B)]
    G=[[sum(r[i]*r[j] for r in D) for j in range(16)] for i in range(16)]
    # The realification preserves operator norm. The combined norm error
    # of W rounding and U rounding is <= sqrt(32)/2^(p+100) + radius.
    pad=F(6,1<<100)+radius*(1<<p)
    scale=10**24
    assert pad<F(1,scale)
    m=round(F(row['op_ratio'])*scale)
    def test(k):
        # ||D||_op < 2^100 k/scale iff this matrix is positive definite.
        return positive([[(k*k<<200)*(i==j)-scale**2*G[i][j] for j in range(16)] for i in range(16)])
    assert m>2 and not test(m-1) and test(m+1)
    lo,hi=m-2,m+2
    assert F(lo,scale)<F(row['op'])*(1<<p)<F(hi,scale)<F(obj['proof']['bound'])*(1<<p)<F(294,1000)
    return dict(target=tag,p=p,op_over_eps_lo=format(Decimal(lo)/scale,'f'),op_over_eps_hi=format(Decimal(hi)/scale,'f'),width='4e-24')

if __name__=='__main__':
    rows=sorted((check(f) for f in (root/'raw').glob('*.json')),key=lambda a:(a['target'],a['p']))
    assert len(rows)==87
    if root.resolve()==Path(__file__).resolve().parents[2]/'results/precision':
        with (root/'exact_norms.csv').open('w',newline='') as out:
            writer=csv.DictWriter(out,fieldnames=rows[0].keys())
            writer.writeheader();writer.writerows(rows)
    elif (root/'exact_norms.csv').exists():
        with (root/'exact_norms.csv').open(newline='') as src:
            assert list(csv.DictReader(src))==[{k:str(v) for k,v in r.items()} for r in rows]
    print(len(rows),'exact operator-norm enclosures passed')
