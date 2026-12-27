"""Certify rounded Haar inputs exactly, starting from a stored binary64 draw.
No floating QR, square root, determinant or trigonometric function enters the proof.
"""
import argparse,csv,hashlib,json,math,os,sys,time
from pathlib import Path
from fractions import Fraction as F
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name]='1'
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE))
import targets
if not __debug__:raise RuntimeError('Enable assertions')
def mul(z,v):
    x,y=z;a,b=v
    return (x*a-y*b,x*b+y*a)
def sub(z,v):
    return (z[0]-v[0],z[1]-v[1])
def inner(u,v):
    a=b=0
    for (x,y),(r,s) in zip(u,v):
        a+=x*r+y*s;b+=x*s-y*r
    return (a,b)
def primitive(u):
    d=math.gcd(*(x for z in u for x in z))
    assert d>0,'rank deficient draw'
    return [(x//d,y//d)for x,y in u]
def determinant(cols):
    # Leading-row Laplace expansion in a column mask.
    vals=[(1,0)]
    for mask in range(1,1<<len(cols)):
        idx=mask.bit_count()-1
        a=b=0
        for j,col in enumerate(cols):
            if mask&(1<<j):
                x,y=mul(col[idx],vals[mask^(1<<j)])
                sign=1-2*((mask>>(1+j)).bit_count()&1)
                a+=sign*x;b+=sign*y
        vals.append((a,b))
    return vals[-1]
def exact_target(tag):
    raw=targets.draw(tag)
    assert raw.shape==(2,8,8) and 0<=tag<500
    dyadic=[float(x).as_integer_ratio() for x in raw.flat]
    D=max(d for x,d in dyadic)
    assert all(D%d==0 for x,d in dyadic)
    a=[x*(D//d) for x,d in dyadic]
    cols=[];norms=[]
    for j in range(8):
        u=[(a[8*i+j],a[64+8*i+j])for i in range(8)]
        for v,s in zip(cols,norms):
            coef=inner(v,u)
            u=primitive([sub((x*s,y*s),mul(w,coef))for (x,y),w in zip(u,v)])
        assert all(inner(v,u)==(0,0) for v in cols)
        cols.append(u);norms.append(inner(u,u)[0]);assert norms[-1]>0
    d,e=determinant(cols);S=math.prod(norms)
    assert d*d+e*e==S
    cols[-1]=[mul(z,(d,-e)) for z in cols[-1]]
    norms[-1]*=S
    assert math.prod(norms)==S*S and determinant(cols)==(S,0)
    assert all(inner(a,b)==(norms[j] if j==k else 0,0) for j,a in enumerate(cols) for k,b in enumerate(cols))
    return cols,norms,dict(tag=tag,draw_sha256=hashlib.sha256(raw.astype('<f8').tobytes()).hexdigest(),draw_bits=D.bit_length()-1,norm_bits=max(v.bit_length()for v in norms),det_bits=S.bit_length(),exact_su8=True)
def nearest(x,s,bits):
    a=(x*x)<<(2*bits)
    k=math.isqrt(a//s)
    cmp=(a<<2)-s*(2*k+1)**2
    n=k+int(cmp>0 or (cmp==0 and k%2))
    return n if x>=0 else -n
def enclose(x,s,r):
    a=(x*x)<<(2*r);k=math.isqrt(a//s);h=k+int(s*k*k<a)
    assert s*k*k<=a<=s*h*h and h-k<=1
    return (k,h) if x>=0 else (-h,-k)
def rounded(cols,norms,bits,r=200):
    assert bits<r
    data={'denominator':1<<bits};sq=0
    for k,key in enumerate(('real_numerators','imag_numerators')):
        arr=[[0]*8 for _ in range(8)]
        for j,(col,s) in enumerate(zip(cols,norms)):
            for i,z in enumerate(col):
                n=nearest(z[k],s,bits);arr[i][j]=n
                lo,hi=enclose(z[k],s,r)
                c=n<<(r-bits)
                e=max(c-lo,hi-c)
                assert e<1<<(r-bits-1),'enclosure touches rounding boundary'
                sq+=e*e
        data[key]=arr
    # ||matrix error||_op <= ||matrix error||_F <= upper / 2^r < 2^-64.
    upper=math.isqrt(sq);upper+=int(upper*upper<sq)
    assert upper*upper>=sq and (upper<<64)<(1<<r)
    assert sq<<(2*bits)<=32<<(2*r)
    return data,F(upper,1<<r)
def reround(grid,bits):
    den=grid['denominator']
    return {'denominator':1<<bits,**{k:[[round(F(x<<bits,den))for x in row]for row in m]for k,m in grid.items()if k!='denominator'}}
def digest(grid):
    return hashlib.sha256(json.dumps(grid,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def verify(tag,full=None,paired=None):
    cols,norms,row=exact_target(tag)
    grid71,b71=rounded(cols,norms,71)
    grid127,b127=rounded(cols,norms,127)
    assert reround(grid127,71)==grid71
    # This independent numerical reference is used for comparison only.
    ref=targets.mp_target(tag,100)
    mp=targets.mp
    with mp.workdps(100):
        for b,g in ((71,grid71),(127,grid127)):
            for key,part in [('real_numerators',mp.re),('imag_numerators',mp.im)]:
                assert g[key]==[[int(mp.nint(part(ref[i,j])*(1<<b))) for j in range(8)] for i in range(8)]
    if full is not None:assert grid71==full
    if paired is not None:assert grid127==paired
    return dict(**row,enclosure_bits=200,grid71_sha256=digest(grid71),grid127_sha256=digest(grid127),
         frob71_upper=str(b71),frob127_upper=str(b127),frob71_over_radius=float(b71*(1<<64)),frob127_over_radius=float(b127*(1<<64)),
         same_baseline=True,mp100_agrees=True,archived71=full is not None,archived127=paired is not None,oracle_ball=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,default=HERE/'inputs.csv')
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=100)
    p.add_argument('--paired',type=Path,default=BASE/'metrics'/'targets',help='directory of 127-bit grids named ID.json')
    args=p.parse_args();rows=[]
    for tag in range(args.start,args.stop):
        full=json.loads((BASE/'full'/'records'/f'{tag}.json').read_text())['grid']
        paired=None
        if args.paired:paired=json.loads((args.paired/f'{tag}.json').read_text())
        row=verify(tag,full,paired);rows.append(row)
    with args.out.open('w',newline='')as f:
        w=csv.DictWriter(f,list(rows[0]));w.writeheader();w.writerows(rows)
    print('exact input checks',len(rows),'max fraction of oracle radius at 71 and 127 bits',
          *(max(z[k] for z in rows) for k in ('frob71_over_radius','frob127_over_radius')))
if __name__=='__main__':main()
