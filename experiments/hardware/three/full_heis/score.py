"""Reuse the full, checked three-wire benchmark protocol on one extra target."""
import sys,json,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import run_ions as ion, independent as ind
from exact_heis import complex128,np
if not __debug__:raise RuntimeError('Enable Python assertions')
ion.HERE=here
ind.ROOT=here
ion.targets.target=ind.targets.target=complex128
ion.targets.name=lambda j:'FullHeisenberg'
calib=ion.check_calibration()
m,g,w=ion.circuit_scores(600)
ion.write('main.csv',m)
ion.write('grid.csv',g)
np.save(here/'witnesses.npy',np.asarray(w))
results=[]
for r,v in zip(m,w):
    print(r['scheme'],r['layers'],r['avg'],r['lo'],r['hi'],r['gap'])
    avg,trial=ind.direct(600,r['scheme'],v)
    assert abs(np.linalg.norm(v)-1)<1.e-12
    results.append(dict(id=600,scheme=r['scheme'],avg=avg,witness=trial,
                        avg_abs_diff=abs(avg-r['avg']),witness_abs_diff=abs(trial-r['hi'])))
ion.write('independent.csv',results)
meta={k:max(r[k] for r in results) for k in ('avg_abs_diff','witness_abs_diff')}
assert max(meta.values())<1.e-10
meta.update(calibration_error=calib,min_nonzero_noise_margin=min(row['avg']-row['avg_lower'] for row in g if row['p2']>0))
assert meta['min_nonzero_noise_margin']>0
(here/'checks.json').write_text(json.dumps(meta,indent=2)+'\n')
print(meta)
