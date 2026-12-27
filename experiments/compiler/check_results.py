"""Verify every returned L-BFGS-B point and enclose all p=27 cohort errors without native code."""
from pathlib import Path
from fractions import Fraction as F
import sys,json
import numpy as np
from decimal import Decimal
import os,csv
HERE=Path(__file__).resolve().parent
ROOT=Path(os.environ.get('SU8_COMPILER_DATA', HERE/'results'))
def read(name):
    with (ROOT/name).open(newline='') as f:
        return list(csv.DictReader(f))
sys.path.insert(0,str(HERE/'precision/audit'))
from enclose import check as check_norm
import codec63,targets
# NumPy evaluator from the R4 project, independently of its native objective.
def unitary(z):
    i=np.eye(2);x=np.array([[0,1],[1,0]]);y=1j*np.array([[0,-1],[1,0]]);s=np.diag([1,-1])
    def q(k,n):
        a,b,c=z[k:k+3];u,v=np.cos(a), np.sin(a)
        if n==3:return u*(np.cos(b)*i+1j*np.sin(b)*s)+1j*v*(np.cos(c)*x+np.sin(c)*y)
        if n==2:return u*i+1j*v*(np.cos(b)*x+np.sin(b)*y)
        return u*i+1j*v*(s if k==3 else y)
    w=np.eye(8);h=42
    for j in range(9):
        if j>0:
            # Original (non-compensated) R2 physical circuit.
            a=0 if j==7 else (np.pi/4 if j==6 else z[h]); h+=j not in (6,7)
            b=0 if j==3 else z[h]; h+=j!=3
            c=z[h];h+=1
            zz=np.kron(s,s)
            w=np.exp(1j*np.diag(a*np.kron(zz,i)+b*np.kron(s,np.kron(i,s))+c*np.kron(i,zz)))[:,None]*w
        u=q(0,3) if not j else (i-1j*x-1j*y+1j*s)/2 if j in (3,5) else q(4,1)@q(3,1)@np.diag(np.exp([-1j*np.pi/4,1j*np.pi/4])) if j==8 else i
        l=q(5+2*j,3 if j==8 else 2)
        r=q([24,26,28,30,32,34,37,38,39][j],2 if j<5 else 3 if j in (5,8) else 1)
        w=np.kron(u,np.kron(l,r))@w
    assert h==63
    return w
class Record:
    def __init__(self,record):self.record=record
    def read_text(self):return json.dumps(self.record)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    norms=[]
    for entry in read('cohort27/summary.csv'):
        i=int(entry['id'])
        obj=json.loads((ROOT/f'cohort27/{i:03d}.json').read_text())
        packet=bytes.fromhex(obj['packet'])
        b=codec63.verify(packet,obj['oracle'],F(1,1<<27),F(1,1<<64))
        assert b==obj['verify'] and entry['packet_sha256']==b['packet_sha256']
        codec63._su8(*codec63.reconstruct(codec63.decode(packet)))
        assert entry['op']==obj['op'] and float(entry['b'])==float(F(b['bound']))
        rec=Record(dict(summary=dict(p=27,target=i,op=entry['op'],op_ratio=str(Decimal(entry['op'])*2**27)),
                        packet=obj['packet'],target=obj['oracle'],proof=b))
        norms.append(check_norm(rec))
    assert len(norms)==100
    if ROOT.resolve()==HERE/'results':
        with (ROOT/'cohort27/exact_norms.csv').open('w',newline='') as out:
            writer=csv.DictWriter(out,fieldnames=norms[0].keys())
            writer.writeheader();writer.writerows(norms)
    elif (ROOT/'cohort27/exact_norms.csv').exists():
        assert read('cohort27/exact_norms.csv')==[{k:str(v) for k,v in r.items()} for r in norms]
    print(len(norms),'cohort p=27 exact norm intervals verified')
    delta=0.
    rows=read('benchmark/summary.csv')
    for i,r in enumerate(rows):
        q=json.loads((ROOT/f'benchmark/{i:02d}.json').read_text())
        assert {k:str(v) for k,v in q['summary'].items()}==r
        assert len(q['starts'])==16
        T=targets.target(i)
        hits=[]
        for j,trial in enumerate(q['starts']):
            err=np.linalg.norm(unitary(np.array(trial['coordinates']))-T,2)
            delta=max(delta,abs(err-trial['op']))
            assert abs(err-2**-27)>1e-14 and (err<2**-27)==trial['hit']
            if trial['hit']:hits.append(j+1)
        assert int(r['first_success_start'])==hits[0] and int(r['successes'])==len(hits)
        assert sum(a['seconds'] for a in q['starts'][:hits[0]])==float(r['first_success_s'])
        assert sum(a['seconds'] for a in q['starts'])==float(r['all16_s'])
    assert len(rows)==64 and delta<5e-14
    print(16*len(rows),'variational outputs rechecked, maximum residual difference',delta)
