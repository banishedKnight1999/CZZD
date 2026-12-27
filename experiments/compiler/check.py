"""Check precision, certificates and matched timings in results/."""
import argparse
from csv import DictReader,DictWriter
from decimal import Decimal as D
from fractions import Fraction as F
from hashlib import sha256
import json,math,sys,os,subprocess
from pathlib import Path
from statistics import median

if not __debug__:
    raise RuntimeError('Run without -O')
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'precision/audit'))
import codec63

def table(path):
    with path.open(newline='',encoding='utf-8-sig') as h: return list(DictReader(h))

def read(path):
    return json.loads(path.read_text())

def packet(obj, p, expected_hash, verify=False):
    b=bytes.fromhex(obj['packet'])
    proof=obj.get('verify') or obj['proof']
    assert proof['passed'] and codec63.read_frame(b)[0]==proof['p']==p
    assert proof['A_count']==8 and proof['exact_gate_norms']
    assert sha256(b).hexdigest()==expected_hash==proof['packet_sha256']
    assert len(b)==proof['packet_bytes']==codec63.size(p)
    if p==27: assert len(b)==323 and proof['payload_bytes']==284
    radius=F(1,1<<(p+37))
    if verify:
        assert proof==codec63.verify(b,obj.get('oracle') or obj['target'],F(1,1<<p),radius)
        codec63._su8(*codec63.reconstruct(codec63.decode(b)))
    assert F(obj.get('radius') or obj['grid_radius'])<radius
    return F(proof['bound'])

def interval(row,op,b):
    eps=F(1,1<<int(row['p']))
    a,c=F(row['op_over_eps_lo']),F(row['op_over_eps_hi'])
    assert c-a==F(row['width'])==F('4e-24')
    assert 0<a<op/eps<c<b/eps<F('0.294')

def precision(base,verify):
    data=base/'precision'
    rows=table(data/'summary.csv')
    norms={(int(r['target']),int(r['p'])):r for r in table(data/'exact_norms.csv')}
    by_id={(int(r['target']),int(r['p'])):r for r in rows}
    P=sorted([*range(10,251,10),12,27])
    keys={(i,p) for i in range(3) for p in P}|{(504,p) for p in (10,27,70,130,190,250)}
    assert len(rows)==87 and by_id.keys()==norms.keys()==keys
    ms={int(r['p']):r for r in table(data/'haar_medians.csv')}
    assert sorted(ms)==P
    for (i,p),r in by_id.items():
        raw=read(data/'raw'/f'{i}_{p}.json')
        assert r=={k:str(v) for k,v in raw['summary'].items()}
        assert raw['exact_SU8'] and r['branch']==('projected' if i==504 else 'local')
        assert r['family']==('near' if i==504 else 'Haar')
        b=packet(raw,p,r['packet_sha256'],verify)
        interval(norms[i,p],F(r['op']),b)
        assert b*(1<<p)<F('0.05485') and math.isclose(float(r['b']),float(b),rel_tol=1e-14)
        assert math.isclose(float(r['epsilon']),2**-p,rel_tol=1e-14)
        assert math.isclose(float(r['envelope']),.294*2**-p,rel_tol=1e-14)
        assert float(r['wall_s'])>0
    for p,m in ms.items():
        for k in ('op','b','op_ratio','b_ratio','wall_s'):
            assert D(m[k])==median(D(by_id[i,p][k]) for i in range(3))
    assert format(float(ms[250]['op']),'.4e')=='1.3563e-77'
    assert format(float(ms[10]['op']),'.4e')=='2.5121e-05'
    assert [format(float(ms[p]['b']),'.4e') for p in (10,250)]==['4.5463e-05','2.0806e-77']
    for p in [10,27]:
        v=read(data/'ordered'/f'504_{p}.json')
        assert v['summary']['branch']=='ordered'
        assert v['target']==read(data/'raw'/f'504_{p}.json')['target']
        b=packet(v,p,v['summary']['packet_sha256'],verify)
        assert 0<F(v['summary']['op'])<b<F('0.294')/(1<<p)
    print('Figure 4(a): 81 Haar runs + 6 repeated-spectrum runs, 27 medians. Separate ordered checks: 2.')
    return by_id

def cohort(base,sweep,verify):
    data=base/'cohort27'
    rows=table(data/'summary.csv')
    assert [int(r['id']) for r in rows]==list(range(100))
    norms={int(r['target']):r for r in table(data/'exact_norms.csv')}
    assert sorted(norms)==list(range(100))
    for i,r in enumerate(rows):
        obj=read(data/f'{i:03d}.json')
        b=packet(obj,27,r['packet_sha256'],verify)
        assert r['op']==obj['op'] and float(b)==float(r['b'])
        interval(norms[i],F(r['op']),b)
        if i<3:
            assert (r['packet_sha256']==sweep[i,27]['packet_sha256'])==(i!=1)
            assert obj['oracle']==read(base/'precision'/'raw'/f'{i}_27.json')['target']
    assert format(median(float(r['op']) for r in rows),'.4e')=='1.8120e-10'
    print('Appendix C.4: 100 default p=27 packets. Scaled interval widths for all 187 main records: 4e-24.')
    return rows

def timings(base,refs=None,save=False):
    data=base/'benchmark'
    rows=table(data/'summary.csv')
    assert [int(r['id']) for r in rows]==list(range(64))
    for i,r in enumerate(rows):
        q=read(data/f'{i:02d}.json')
        assert {k:str(v) for k,v in q['summary'].items()}==r
        assert r['order']==('lb-first' if i%2 else 'local-first')
        if refs is not None: assert r['packet']==refs[i]['packet_sha256']
        tries=q['starts']
        assert [x['start'] for x in tries]==list(range(1,17))
        for t in tries:
            assert t['hit']==(t['op']<2**-27) and 0<t['seconds'] and len(t['coordinates'])==63
        hits=[x['start'] for x in tries if x['hit']]
        assert len(hits)==int(r['successes']) and int(r['first_success_start'])==hits[0]
        assert min(x['op'] for x in tries)==float(r['best_op'])
        assert sum(x['seconds'] for x in tries[:hits[0]])==float(r['first_success_s'])
        assert sum(x['seconds'] for x in tries)==float(r['all16_s'])
    assert all(float(r['local_s'])>0 for r in rows)
    stats=[]
    for key in ('local_s','first_success_s','all16_s','first_success_start'):
        a=sorted(float(r[key]) for r in rows)
        # Linear interpolation at the same sample index as numpy.percentile.
        x=.95*(len(a)-1); j=int(x)
        stats.append(dict(metric=key,median=median(a),q95=a[j]+(a[j+1]-a[j])*(x-j),maximum=a[-1]))
    if save:
        with (base/'benchmark_stats.csv').open('w',newline='') as h:
            w=DictWriter(h,fieldnames=list(stats[0]));w.writeheader();w.writerows(stats)
        return
    reference=table(base/'benchmark_stats.csv')
    assert len(reference)==4
    for a,b in zip(stats,reference):
        assert a['metric']==b['metric']
        assert all(math.isclose(a[k],float(b[k]),rel_tol=1e-14) for k in ('median','q95','maximum'))
    print('64 targets, 1,024 starts. Median times (s)', *(round(r['median'],3) for r in stats[:3]))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packets',action='store_true',help='Reconstruct 189 matrices and recheck integer certificates.')
    parser.add_argument('--deep',action='store_true',help='Regenerate inputs, bound norms and replay every optimizer result (NumPy and mpmath).')
    args=parser.parse_args()
    base=HERE/'results'
    if not (base/'benchmark_stats.csv').is_file():
        parser.error('Run python3 -B run.py all before checking results.')
    sweep=precision(base,args.packets)
    refs=cohort(base,sweep,args.packets)
    timings(base,refs)
    if args.deep:
        env=dict(os.environ,SU8_COMPILER_DATA=str(base))
        for cmd in [['precision/audit/check.py'], ['precision/audit/check.py',*sorted((base/'precision/ordered').glob('*.json'))],['precision/audit/enclose.py'],['check_results.py']]:
            subprocess.run([sys.executable,'-B',*cmd],cwd=HERE,check=True,env=env)
    print('Compiler checks passed.')
