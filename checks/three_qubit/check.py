"""Recompute the main simulation comparisons in Section 7.2 from local ions.csv and atoms.csv."""
import csv
from statistics import median
from pathlib import Path
for model in ['ions','atoms']:
    records={}
    with Path(__file__).with_name(model+'.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            key=(float(row['p2']),int(row['target_id']),row['method'])
            assert key not in records
            records[key]=float(row['F_av'])
    rates=sorted(set(k[0] for k in records))
    assert len(rates)==22 and len(records)==6600 and rates[0]==0.0002 and rates[-1]==0.01
    reductions=[]
    for p in rates:
        c,b,q=([records[p,i,k] for i in range(100)] for k in ['CZZD','Block-ZXZ','QSD'])
        assert all(x>y and x>z for x,y,z in zip(c,b,q))
        r=100*(1-(1-median(c))/(1-median(b)))
        reductions.append(r)
        if p==0.005:
            print(model, 'F_av (%)', round(100*median(c),3),round(100*median(b),3), 'reduction (%)',round(r,2))
            assert round(r,2)=={'ions':41.96,'atoms':18.66}[model]
    print(model, 'range (%)',round(min(reductions),2),round(max(reductions),2),'2200 matched cases OK')
