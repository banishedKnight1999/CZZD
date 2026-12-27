"""Produce paired-target medians without mixing the near-degenerate family."""
from pathlib import Path
from decimal import Decimal, getcontext
from statistics import median
from csv import DictReader, DictWriter
getcontext().prec=48
rows=list(DictReader(Path('summary.csv').open(newline='')))
ha=[row for row in rows if row['family']=='Haar']
near=[row for row in rows if row['family']=='near']
data=[]
for p in sorted(set(map(int,(r['p'] for r in ha)))):
    rr=[r for r in ha if int(r['p'])==p]
    assert sorted(int(r['target']) for r in rr)==[0,1,2]
    row={'p':p,'n':len(rr),'epsilon':rr[0]['epsilon'],'envelope':rr[0]['envelope']}
    for col in ['op','b','op_ratio','b_ratio','wall_s']:
        row[col]=median(Decimal(r[col]) for r in rr)
    data.append(row)
    if p in (10,12,27,250):print(row)
assert len(data)==27
with Path('haar_medians.csv').open('w',newline='') as dst:
    out=DictWriter(dst,fieldnames=data[0].keys());out.writeheader();out.writerows(data)
for family in (ha,near):
    print(family[0]['family'],len(family))
    for k in ('op_ratio','b_ratio'):
        x=[Decimal(row[k]) for row in family]
        print(k,min(x),max(x))
