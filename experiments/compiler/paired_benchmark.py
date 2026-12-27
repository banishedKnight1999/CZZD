"""Interleaved local and L-BFGS-B runs on 64 matched targets. No old timings imported."""
import os,sys,time,json,csv,statistics
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[var]='1'
ROOT=Path(__file__).resolve().parent
R4=ROOT/'engine'
sys.path[:0]=[str(R4/'fast'),str(R4/'lbfgs')]
import accelerated, targets, run as lb
import numpy as np
DEST=ROOT/'results'/'benchmark'
def warm():
    accelerated.recover(accelerated.make_target(targets.mp_target(110),27),27)
    lb.solve(lb.start(110,0),targets.target(110),100)
def test(i):
    obj=json.loads((ROOT/'results'/'cohort27'/f'{i:03d}.json').read_text())
    target=targets.target(i)
    results=[]
    order='local-first' if i%2==0 else 'lb-first'
    for k in (['local','lb'] if i%2==0 else ['lb','local']):
        if k=='lb':
            for j in range(16):
                rec,x=lb.solve(lb.start(i,j),target,8000)
                rec.update(start=j+1,coordinates=x.tolist(),hit=rec['op']<2**-27)
                results.append(rec)
        else:
            t=time.perf_counter()
            blob,proof=accelerated.recover(obj['oracle'],27)
            dt=time.perf_counter()-t
            assert blob.hex()==obj['packet']
    hit=next((r['start'] for r in results if r['hit']),None)
    row=dict(id=i,order=order,local_s=dt,first_success_s=sum(r['seconds'] for r in results[:hit]) if hit else None,
             all16_s=sum(r['seconds'] for r in results),first_success_start=hit,
             successes=sum(r['hit'] for r in results),best_op=min(r['op'] for r in results),packet=obj['verify']['packet_sha256'])
    (DEST/f'{i:02d}.json').write_text(json.dumps(dict(summary=row,starts=results),indent=1))
    return row
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    DEST.mkdir(exist_ok=True,parents=True)
    lb.check()
    with ProcessPoolExecutor(max_workers=2,initializer=warm) as pool:
        rows=[]
        for row in pool.map(test,range(64)):
            rows.append(row)
            print(row['id'],row['first_success_start'],row['local_s'],row['all16_s'],flush=True)
    with (DEST/'summary.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
    print('First run hits',sum(r['first_success_start']==1 for r in rows),'missed',sum(not r['successes'] for r in rows))
    for key in ('local_s','first_success_s','all16_s','first_success_start'):
        print(key,np.percentile([r[key] for r in rows if r[key] is not None],[50,95,100]))
