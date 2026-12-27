"""Integer verification of packets and explicit bounds relative to supplied block matrices."""
from pathlib import Path
import json, math, sys
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'compiler'/'engine'/'compiler'))
import codec63 as codec

def budget(m, eps):
    if not 0 < eps < 1 or m < 0:
        raise ValueError("Require 0 < epsilon < 1 and M >= 0")
    if not m:
        return 0
    n = (m*eps.denominator + eps.numerator-1)//eps.numerator
    return (n-1).bit_length()

def count_depth(n, schedule):
    busy = [0]*n
    total = 0
    for group in schedule:
        if len(set(group)) != len(group) or any(i<0 or i>=n for i in group):
            raise ValueError("Bad wire list")
        if len(group) < 2:
            continue
        end = 1+max(busy[q] for q in group)
        for q in group:
            busy[q]=end
        total+=1
    return {'count':total,'depth':max(busy,default=0)}

def input_radius(target, P):
    """Exact defect bounds for a nearby SU(8) reference (see README)."""
    cols, d = codec._target(target)
    sq = lambda v: v[0] ** 2 + v[1] ** 2
    defect = 0
    for i, left in enumerate(cols):
        for j, right in enumerate(cols):
            g = (-d * d * int(i == j), 0)
            for (x, y), z in zip(left, right):
                g = codec._add(g, codec._mul((x, -y), z))
            defect += sq(g)
    minors = [(1, 0)]
    for subset in range(1, 256):
        r = subset.bit_count() - 1
        det = (0, 0)
        for j in range(8):
            if subset & (1 << j):
                term = codec._mul(cols[j][r], minors[subset ^ (1 << j)])
                if (subset >> (j + 1)).bit_count() % 2:
                    term = (-term[0], -term[1])
                det = codec._add(det, term)
        minors.append(det)
    det_defect = sq(codec._add(minors[-1], (-d ** 8, 0)))
    assert defect << (2 * (P + 39)) < d ** 4
    assert det_defect << (2 * (P + 39)) < d ** 16


def check_one(record):
    """Column-major exact rational decoder. The listed phase is normalized to unit length."""
    p = record['p']
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    input_radius(record['target'],p)
    blob = bytes.fromhex(record['packet'])
    cert = codec.verify(blob,record['target'],F(1,1<<p),F(1,1<<(p+37)))
    b = F(cert['bound'])
    if b*(1<<p) >= F(294,1000):
        raise ValueError('Block exceeds the CZZD estimate')
    cols,d = codec.reconstruct(codec.decode(blob))
    codec._su8(cols,d)
    r,s = map(F,record['phase'])
    if r*r+s*s == 0:
        raise ValueError('Zero phase')
    sq=F(0)
    for i,row in enumerate(zip(*cols)):
        for j,(x,y) in enumerate(row):
            u,v = map(F,record['matrix'][i][j])
            sq+=((r*x-s*y)/d-u)**2 + ((s*x+r*y)/d-v)**2
    # Round the Frobenius norm up by less than or equal to 2^(-p-80).
    # Normalizing the phase costs at most |1 - (r^2+s^2)| in operator norm.
    t=1<<(p+80)
    delta=F(math.isqrt(sq.numerator*t*t//sq.denominator)+1,t)+abs(1-r*r-s*s)
    return b,delta

def verify(report):
    events=report['steps']
    eps=F(report['epsilon'])
    m=sum('packet_id' in e for e in events)
    p=budget(m,eps)
    if (m,p)!=(report['M'],report['p']):
        raise ValueError("Wrong multiplicity or precision")
    bounds=[]
    for rec in report['packets']:
        if rec['p']!=p or len(rec['matrix'])!=8 or any(len(row)!=8 for row in rec['matrix']):
            raise ValueError('Invalid matrix or precision')
        bounds.append(check_one(rec))
    calls=[]; B=F(0); prod=F(1)
    for event in events:
        w=event['wires']
        if 'packet_id' in event:
            k=event['packet_id']
            if not 0<=k<len(bounds) or len(w)!=3:
                raise ValueError('Invalid packet event')
            b,delta=bounds[k]
            B+=b
            prod*=1+delta
            calls.extend([w]*8)
        else:
            calls.append(w)
    if B>F(294,1000)*eps or prod-1>=eps:
        raise ValueError('Aggregate error exceeds budget')
    return dict(**count_depth(report['qubits'],calls), sum_b=str(B),
                matrix_bound=str(prod-1), sum_b_float=float(B), matrix_bound_float=float(prod-1))

if __name__=='__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 -BS bounds.py path/to/run.json')
    report=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    result=verify(report)
    if result != report['CZZD']:
        raise SystemExit("Recorded totals do not match the packets")
    if budget(15,F(1,10**8))!=31 or budget(0,F(1,10**8))!=0:
        raise SystemExit('Precision check failed')
    print('Block verification OK',report['M'],'replacements,',len(report['packets']),'unique,',
          result['count'],'calls, depth',result['depth'],'matrix bound',result['matrix_bound_float'])
