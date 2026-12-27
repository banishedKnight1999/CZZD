"""Run three-qubit compilation experiments and verify the generated packets."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE=Path(__file__).resolve().parent
OUT=HERE/'results'
if not __debug__:
    raise RuntimeError('Run without -O')
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[k]='1'
os.environ['SU8_CLOSURE']=str(HERE/'engine/precision')
if sys.platform.startswith('linux') and 'SU8_FLINT_LIBRARY' not in os.environ:
    for lib in (Path(os.environ.get('FLINT_PREFIX','/usr'))/'lib').glob('**/libflint.so'):
        os.environ['SU8_FLINT_LIBRARY']=str(lib.resolve())
        break
os.environ['SU8_COMPILER_DATA']=str(OUT)
os.environ['PYTHONDONTWRITEBYTECODE']='1'

def python(script,*args,cwd=HERE):
    subprocess.run([sys.executable,'-Bu',str(HERE/script),*map(str,args)],cwd=cwd,check=True)

def one(job):
    i,p,branch=job
    root=OUT/'precision'
    root.mkdir(exist_ok=True,parents=True)
    python('precision/scan.py',i,p,branch,cwd=root)
    name=Path('precision','ordered' if branch=='ordered' else 'raw',f'{i}_{p}.json')
    summary=json.loads((OUT/name).read_text())['summary']
    assert (summary['target'],summary['p'],summary['branch'])==(i,p,branch), name
    return OUT/name

def smoke():
    paths=[one((i,10,branch)) for branch,i in [('local',0),('projected',504),('ordered',504)]]
    python('precision/audit/check.py',*paths)
    subprocess.run([sys.executable,'-B','-c',
      'import cohort27 as c; c.D.mkdir(exist_ok=True,parents=True); print(c.work((0,False)))'],cwd=HERE,check=True)
    subprocess.run([sys.executable,'-B','-c',
      'import paired_benchmark as b; b.DEST.mkdir(exist_ok=True,parents=True); b.lb.check(); b.warm(); print(b.test(0))'],cwd=HERE,check=True)
    from check import packet,read
    trial=read(OUT/'benchmark/00.json')
    packet(read(OUT/'cohort27/000.json'),27,trial['summary']['packet'],verify=True)
    assert [r['start'] for r in trial['starts']]==list(range(1,17))
    print('Verified four packets and all 16 benchmark starts.')

def sweep():
    params=[(i,p,'local') for p in [250,10,12,27,*range(20,250,10)] for i in range(3)]
    params += [(504,p,'projected') for p in [250,10,27,70,130,190]]
    # Cython fixes the dyadic scale at import. Each job needs its own process.
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(one,params))
    python('precision/scan.py',cwd=OUT/'precision')
    python('precision/medians.py',cwd=OUT/'precision')
    python('precision/audit/check.py')
    python('precision/audit/enclose.py')

def ordered():
    for p in (10,27):
        one((504,p,'ordered'))
    python('precision/audit/check.py',*(OUT/'precision/ordered'/f'504_{p}.json' for p in (10,27)))

def benchmark():
    if not (OUT/'cohort27/summary.csv').exists():python('cohort27.py')
    python('paired_benchmark.py')
    from check import timings
    timings(OUT,save=True)
    python('check_results.py')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('job',choices=('smoke','precision','ordered','cohort','benchmark','all'))
    job=parser.parse_args().job
    if not (HERE/'engine/fast/dyad.so').exists():
        raise SystemExit('Build the native code first with sh engine/build.sh')
    OUT.mkdir(exist_ok=True)
    if job=='smoke':
        if any((OUT/d/'summary.csv').exists() for d in ('precision','cohort27','benchmark')):
            raise SystemExit('Smoke tests must not overwrite a full run. Move results/ aside first.')
        smoke()
    if job in ('precision','all'):sweep()
    if job in ('ordered','all'):ordered()
    if job in ('cohort','all'):python('cohort27.py')
    if job in ('benchmark','all'):benchmark()
    if job=='all':python('generate_fig4.py',OUT)
