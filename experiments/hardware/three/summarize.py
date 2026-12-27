"""Produce manuscript statistics from the freshly propagated PTMs."""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
from pathlib import Path
import csv, json
import numpy as np

HERE=Path(__file__).resolve().parent
SCHEMES=('qis','zxz','qsd')
DRAW=np.random.default_rng(716785).integers(0,100,size=(10000,100))
def read(file):
    with (HERE/file).open() as f:
        return [{k:(int(v) if k=='id' else v if k in ('scheme','target') else float(v)) for k,v in row.items()} for row in csv.DictReader(f)]

def write(path,rows):
    with (HERE/path).open('w',newline='') as f:
        out=csv.DictWriter(f,list(rows[0]));out.writeheader()
        out.writerows(rows)

def aggregate():
    main=read('main.csv')
    grid=read('grid.csv')
    assert len(main)==312 and len(grid)==23*312
    assert len(set((r['id'],r['scheme'],r['p2']) for r in grid))==len(grid)
    by={(r['id'],r['scheme'],r['p2']):r for r in grid}
    assert all(by[r['id'],r['scheme'],.005]['avg']==r['avg'] for r in main)
    summary=[]
    for label in ('Haar','Toffoli','Fredkin','QFT3','Trotter'):
        for scheme in SCHEMES:
            sub=[r for r in main if r['scheme']==scheme and r['target']==label]
            assert len(sub)==(100 if label=='Haar' else 1)
            m={k:float(np.median([r[k] for r in sub])) for k in ('avg','process','lo','hi','avg_lower','layers','angle','drive','echo_folded','echo','active_ions')}
            summary.append(dict(target=label,scheme=scheme,p2=.005,n=len(sub),**m,
                                gap=m['hi']-m['lo'],max_gap=max(r['gap'] for r in sub),
                                mean_avg=np.mean([r['avg'] for r in sub]),mean_drive=np.mean([r['drive'] for r in sub]),
                                mean_echo=np.mean([r['echo'] for r in sub]),mean_angle=np.mean([r['angle'] for r in sub]),
                                max_ideal_op_err=max(r['ideal_op_err'] for r in sub)))
    write('summary.csv',summary)
    curves=[]; paired=[]
    for p2 in sorted({r['p2'] for r in grid}):
        medians={};boot={};averages={}
        for scheme in SCHEMES:
            group=[by[i,scheme,p2] for i in range(100)]
            a=np.array([r['avg'] for r in group])
            averages[scheme]=a
            medians[scheme]=np.median(a)
            boot[scheme]=np.median(a[DRAW],axis=1)
            ci=np.quantile(boot[scheme],[.025,.975])
            curves.append(dict(p2=p2,scheme=scheme,n=100,avg=medians[scheme],mean_avg=a.mean(),lo95=ci[0],hi95=ci[1],
                               process=np.median([r['process'] for r in group]),mean_process=np.mean([r['process'] for r in group]),
                               q05_avg=np.quantile(a,.05),q95_avg=np.quantile(a,.95)))
        if p2==0:continue
        for scheme in ('zxz','qsd'):
            gain=1-(1-medians['qis'])/(1-medians[scheme])
            boot_gain=1-(1-boot['qis'])/(1-boot[scheme])
            ci=np.quantile(boot_gain,[.025,.975])
            a=averages['qis']; b=averages[scheme]
            proc_gain=1-(1-np.median([by[i,'qis',p2]['process'] for i in range(100)]))/(1-np.median([by[i,scheme,p2]['process'] for i in range(100)]))
            assert abs(proc_gain-gain)<1e-11
            diff=a-b
            paired.append(dict(p2=p2,baseline=scheme,n=100,relative_gain=gain,lo95=ci[0],hi95=ci[1],
                               relative_gain_mean=1-(1-a.mean())/(1-b.mean()),median_of_relative_gains=np.median(1-(1-a)/(1-b)),
                               n_avg_wins=int((diff>0).sum()),min_difference=diff.min(),median_difference=np.median(diff)))
    write('curves.csv',curves)
    write('paired.csv',paired)
    worst={(r['id'],r['scheme']):r for r in main}
    print('Main table p2=0.005 (medians for Haar), in percent')
    for r in summary:
        print(f"{r['target']:8s} {r['scheme']:5s}  m={int(r['layers']):2d}  avg={r['avg']:.6%}  min=[{r['lo']:.6%}, {r['hi']:.6%}] max gap={r['max_gap']:.6%}")
    for scheme in ('zxz','qsd'):
        gains=[r for r in paired if r['baseline']==scheme]
        item=next(r for r in gains if r['p2']==.005)
        margins=[worst[i,'qis']['lo']-worst[i,scheme]['hi'] for i in range(100)]
        low_vs_avg=[worst[i,'qis']['lo']-worst[i,scheme]['avg'] for i in range(100)]
        print(f"{scheme} main relative improvement = {item['relative_gain']:.6%}, 95% paired CI [{item['lo95']:.6%}, {item['hi95']:.6%}]")
        print('Min / max sampled relative gain',min(r['relative_gain'] for r in gains),max(r['relative_gain'] for r in gains))
        print('Min. paired worst-input margin versus serial witness, average',min(margins),min(low_vs_avg))

if __name__=='__main__':aggregate()
