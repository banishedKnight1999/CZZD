"""Run the p=27 Haar cohort from exact dyadic draws, keep and verify each packet."""
from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import sys,os,csv,json,statistics,argparse,time
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
HERE=Path(__file__).resolve().parent
R=HERE/'engine'
sys.path[:0]=[str(R/x) for x in ('fast','compiler','audit','')]
import inputs,codec63,targets,mpmath as mp
import numpy as np
import itertools
def load_plan(path,n):
    with np.load(path,allow_pickle=False) as r:
        return targets.target(int(path.stem)),r['theta'],r['local'],r['phase'].item()
def signs(n):
    wires=np.array(list(itertools.product([1,-1],repeat=n)))
    edges=np.array(list(itertools.combinations(range(n),2)))
    return wires[:,edges[:,0]]*wires[:,edges[:,1]], edges.T
from functools import reduce
D=HERE/'results'/'cohort27'
def work(args):
    i,recheck=args
    file=D/f'{i:03d}.json'
    C,N,meta=inputs.exact_target(i)
    T,b0=inputs.rounded(C,N,127)
    assert b0<F(1,1<<64)
    U=targets.mp_target(i,100)
    if recheck:
        raw=json.loads(file.read_text())
        assert T==raw['oracle'] and meta==raw['draw']
        blob=bytes.fromhex(raw['packet'])
        secs=raw['seconds']
    else:
        import accelerated
        assert T==accelerated.make_target(U,27)
        start=time.perf_counter()
        blob,ev=accelerated.recover(T,27)
        secs=time.perf_counter()-start
    v=codec63.verify(blob,T,F(1,1<<27),F(1,1<<64))
    b=F(v['bound'])
    assert v['passed'] and b<F(294,1000*2**27) and len(blob)==323
    C,d=codec63.reconstruct(codec63.decode(blob))
    codec63._su8(C,d)
    with mp.workdps(100):
        W=mp.matrix([[mp.mpc(x,y)/d for x,y in row] for row in zip(*C)])
        op=mp.svd(W-U,compute_uv=False)[0]
        assert op<b.numerator/mp.mpf(b.denominator)
        op=mp.nstr(op,32)
    if recheck:
        assert raw['verify']==v and abs(float(raw['op'])-float(op))<1.e-26
    else:
        raw=dict(draw=meta,oracle=T,radius=str(b0),packet=blob.hex(),compiler=ev,verify=v,op=op,seconds=secs)
        file.write_text(json.dumps(raw,indent=2,default=str))
    plan=HERE.parent/'hardware'/'three'/'inputs'/'qis'/f'{i}.npz'
    if not plan.exists():
        return dict(id=i,p=27,op=op,b=float(b),op_ratio=float(op)*2**27,b_ratio=float(b*2**27),
                    seconds=secs,bytes=len(blob),packet_sha256=v['packet_sha256'],archive_op='',archive_angle_max='')
    u,theta,K,phase=load_plan(plan,3)
    M=K.copy()
    M[1:]*=np.exp(1j*theta@signs(3)[0].T)[:,None,:]
    w=phase*reduce(np.matmul,M[::-1])
    W64=np.array(W.tolist(),complex)
    delta=np.linalg.norm(w-W64,2)
    assert np.linalg.norm(u-np.array(U.tolist(),complex),2)<1e-14
    angles=np.zeros((8,3))
    for layer,mask,k,nums,div,_ in codec63.factors(*codec63.read_frame(blob)):
        if mask in [6,5,3]:
            angles[layer-1,[6,5,3].index(mask)]=np.arctan2(float(nums[1]),float(nums[0])) if nums else np.pi/4
    dif=abs((angles-theta+np.pi/4)%(np.pi/2)-np.pi/4)
    return dict(id=i,p=27,op=op,b=float(b),op_ratio=float(op)*2**27,b_ratio=float(b*2**27),
                seconds=secs,bytes=len(blob),packet_sha256=v['packet_sha256'],archive_op=delta,archive_angle_max=dif.max())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    parser=argparse.ArgumentParser()
    parser.add_argument('--verify-only',action='store_true')
    parser.add_argument('--workers',type=int,default=2)
    args=parser.parse_args()
    D.mkdir(exist_ok=True,parents=True)
    rows=[]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for r in pool.map(work,((i,args.verify_only) for i in range(100))):
            print(r['id'],r['op'],r['archive_op'],r['archive_angle_max'],flush=True)
            rows.append(r)
    assert len(rows)==100
    if not args.verify_only:
        with (D/'summary.csv').open('w') as f:
            writer=csv.DictWriter(f,fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
    for k in ('op','b','seconds','archive_op','archive_angle_max'):
        a=[float(r[k]) for r in rows if r[k]!='']
        if not a: continue
        print(k,min(a),statistics.median(a),max(a))
