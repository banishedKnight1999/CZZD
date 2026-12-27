"""Isolate the two ion channels at the joint reference calibration."""
from pathlib import Path
import sys, json, csv
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
import run_ions as ion
import numpy as np
if not __debug__:raise RuntimeError('Keep assertions enabled')

def components(x):
    v0,vs,vz,vsz=x
    phase=.5*((vz-v0)+(vsz-vs))
    scattering=.5*((vs-v0)+(vsz-vz))
    assert np.max(abs(v0+phase+scattering-vsz))<1e-15
    assert np.min(phase)>0 and np.min(scattering)>0
    return dict(v0=v0,vs=vs,vz=vz,vsz=vsz,phase=phase,scattering=scattering)

def run():
    with (ROOT/'main.csv').open() as f:
        av={(int(r['id']),r['scheme']):float(r['avg']) for r in csv.DictReader(f)}
    p2=ion.P2[ion.REF]
    lam=ion.RATES[ion.REF]
    assert p2==.005 and ion.check_calibration()<1e-12
    # Batch the four switches with the very same calibrated single-ion error.
    ion.P2=np.full(4,p2)
    ion.RATES=np.full(4,lam)
    data=[]
    zero_diff=both_diff=0.
    for i in range(100):
        U=ion.targets.target(i)
        for scheme in ion.SCHEMES:
            with np.load(ROOT/'inputs'/scheme/f'{i}.npz') as src:
                t,L=ion.fold(src['theta'],src['local'])
                W=ion.circuit(t,L,complex(src['phase'].item()))
            _,s,z=ion.rates(t)
            s[[0,2]]=0
            z[[0,1]]=0
            T=ion.evolve(t,L,U,s,z)
            v=(64-T.trace(axis1=1,axis2=2))/72
            # Noiseless infidelity is below binary64 resolution when subtracted
            # from one. Compute the squared orthogonal residual of ideal W.
            v0=np.linalg.norm(W-U*np.trace(U.conj().T@W)/8,'fro')**2/9
            zero_diff=max(zero_diff,abs(v[0]-v0))
            both_diff=max(both_diff,abs(1-v[3]-av[i,scheme]))
            v[0]=v0
            assert v[0]<min(v[1:3])<=max(v[1:3])<v[3]
            data.append(dict(id=i,scheme=scheme,p2=p2,**components(v)))
    assert max(zero_diff,both_diff)<1e-11
    draw=np.random.default_rng(716785).integers(0,100,size=(10000,100))
    summary=[]
    for scheme in ion.SCHEMES:
        group=[r for r in data if r['scheme']==scheme]
        assert [r['id'] for r in group]==list(range(100))
        x=np.array([[r[k] for r in group] for k in ('v0','vs','vz','vsz')])
        med=components(np.median(x,axis=1))
        boot=components(np.median(x[:,draw],axis=2))
        ci={k+suffix:val for k in boot for suffix,val in zip(('_lo95','_hi95'),np.quantile(boot[k],[.025,.975]))}
        summary.append(dict(scheme=scheme,n=100,p2=p2,**med,**ci))
        print(scheme,med,flush=True)
    ion.write(HERE/'per_target.csv',data)
    ion.write(HERE/'summary.csv',summary)
    checks=dict(p2=p2,lambda_ion=lam,seed=716785,bootstrap=10000,n_circuits=len(data),n_switch_runs=4*len(data),
                max_no_noise_ptm_difference=zero_diff,max_full_difference=both_diff)
    (HERE/'checks.json').write_text(json.dumps(checks,indent=2)+'\n')
    print(checks)
if __name__=='__main__':run()
