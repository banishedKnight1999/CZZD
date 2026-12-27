from r4 import *
import hashlib,csv,subprocess
from math import isqrt,factorial
from targets import draw
sys.path.insert(0,str(base/'audit'))
import inputs
if not __debug__:raise RuntimeError('Assertions must be enabled')
def grid_proof(tag,grid,p):
    # The generated target is defined by the finite binary64 Gaussian samples,
    # followed by exact normalization. Enclose 1/||g|| by integer square root.
    a=[F(float(u)) for u in draw(tag)]
    r=sum(x*x for x in a)
    Q=1<<620
    k=isqrt(Q*Q*r.denominator//r.numerator)
    assert k*k*r<=Q*Q<(k+1)**2*r
    def mul(A,B):
        vals=[u*v for u in A for v in B]
        return min(vals),max(vals)
    x,y,z=[mul([v],(F(k,Q),F(k+1,Q))) for v in a]
    def neg(A):return -A[1],-A[0]
    def trig(t,offset):
        # Two consecutive alternating partial sums, valid for |t|<=3/128.
        assert abs(t)<=F(3,128)
        vals=[(-1)**j*t**(2*j+offset)/factorial(2*j+offset) for j in range(48)]
        return tuple(sorted((sum(vals),sum(vals[:-1]))))
    zero=(F(0),F(0))
    elem=[[ (zero,zero) for _ in range(8)] for _ in range(8)]
    for j,d in enumerate([3,-1,-1,-1]):
        t=F(2*d,256)
        C,S=trig(t,0),trig(t,1)
        X,Y,Z=[mul(axis,S) for axis in (x,y,z)]
        elem[j][j]=(C,Z)
        elem[j+4][j+4]=(C,neg(Z))
        elem[j][j+4]=(Y,X)
        elem[j+4][j]=(neg(Y),X)
    error2=0
    for row in range(8):
        for col in range(8):
            for part,key in enumerate(['real_numerators','imag_numerators']):
                den=grid['denominator']
                assert den==1<<(p+100)
                q=F(grid[key][row][col],den)
                delta=max(abs(v-q) for v in elem[row][col][part])
                assert 2*delta*den<1
                error2+=delta*delta
    k=isqrt(error2.numerator*Q*Q//error2.denominator)+1
    assert F(k,Q)<F(1,1<<(p+37))
    return F(k,Q)
def confirm(tag,p,R,blob,report,dps=180):
    eta=F(1,1<<p)
    if tag<500:
        C,N,_=inputs.exact_target(tag)
        grid,radius=inputs.rounded(C,N,p+100,r=p+200)
        assert grid==R
    else:
        assert tag==504
        radius=grid_proof(tag,R,p)
    assert radius<eta/(1<<37)
    verified=codec63.verify(blob,R,eta,eta/(1<<37))
    assert verified['passed'] and verified['p']==p
    b=F(verified['bound'])
    assert b==F(report['report']['bound']) and b<F(294,1000)*eta
    W,d=codec63.reconstruct(codec63.decode(blob))
    codec63._su8(W,d)
    with mp.workdps(dps):
        U=targets.mp_target(tag,dps)
        w=mp.matrix([[mp.mpc(*W[j][i])/d for j in range(8)] for i in range(8)])
        op=mp.svd(w-U,compute_uv=False)[0]
        assert op<b.numerator/mp.mpf(b.denominator)
        def txt(x):return mp.nstr(x,28)
        row=dict(target=tag,family='Haar' if tag<500 else 'near',p=p,epsilon=txt(mp.mpf(2)**-p),op=txt(op),b=txt(mp.mpf(b.numerator)/b.denominator),envelope=txt(mp.mpf('0.294')*2**-p),op_ratio=txt(op*2**p),b_ratio=float(b/eta),wall_s=report['total_s'],proxy_s=report['proxy_s'],axis_s=report['axis_s'],lift_s=report['lift_s'],word_s=report['word_s'],projection_s=report.get('projection_s',0.),bytes=len(blob),packet_sha256=verified['packet_sha256'],branch=report['branch'])
    return dict(summary=row,proof=verified,exact_SU8=True,grid_radius=str(radius),draw_sha256=hashlib.sha256(draw(tag).astype('<f8').tobytes()).hexdigest(),svd_dps=dps)
def measure(tag,p,branch):
    U=targets.mp_target(tag,180)
    R=pipeline.make_target(U,p)
    if branch=='ordered':
        from global_near import solve
        blob,report=solve(R,p,4352 if p in (10,27) else 4200+40*p)
    elif branch=='local':
        plans=[(p+270,6*p+600),(p+620,9*p+1000)]
        blob,report=accelerated.recover(R,p,plans=plans)
        report['plans']=plans
    elif branch=='projected':
        from physical import solve
        blob,report=solve(R,p)
    else:
        raise ValueError('Unknown branch')
    report['branch']=branch
    result=confirm(tag,p,R,blob,report)
    result.update(target=R,packet=blob.hex(),compiler=report)
    folder=Path('ordered' if branch=='ordered' else 'raw')
    folder.mkdir(exist_ok=True)
    (folder/f'{tag}_{p}.json').write_text(json.dumps(result,default=str,indent=2))
    print(tag,p,result['summary']['op_ratio'],result['summary']['b_ratio'],report['total_s'],flush=True)
def collect():
    rows=sorted((json.loads(fn.read_text())['summary'] for fn in Path('raw').glob('*.json')),key=lambda r:(r['target'],r['p']))
    with Path('summary.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,fieldnames=rows[0].keys())
        writer.writeheader();writer.writerows(rows)
    print('verified points',len(rows))
if __name__=='__main__':
    if len(sys.argv)==1:collect()
    else:measure(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
