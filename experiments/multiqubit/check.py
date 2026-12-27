"""Cross-check four-qubit simulation results. Standard library only."""
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from statistics import median
from zipfile import ZipFile

D = Path(__file__).resolve().parent
RATES = (.0008, .005)
LAYERS = {'czzd48': 48, 'gray56': 56, 'kak76': 76, 'merge94': 94, 'zxz95': 95}
KEYS = {(i, s, p) for i in range(13) for s in LAYERS for p in RATES}


def records(name):
    with (D / name).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))


def read(name):
    rows = [r for r in records(name) if float(r.get('kappa', .5)) == .5]
    data = {(int(r['id']), r['scheme'], float(r['p2'])): r for r in rows}
    assert len(data) == len(rows) and set(data) == KEYS, name
    return data


def check_four():
    ion = read('four_results.csv')
    atom = read('neutral/four/main.csv')
    ion2 = read('four_crosscheck.csv')
    atom2 = read('neutral/replay4.csv')
    assert len(records('neutral/four/main.csv')) == 260
    for key in KEYS:
        assert int(ion[key]['layers']) == int(atom[key]['layers']) == LAYERS[key[1]]
        assert abs(float(ion[key]['echo']) - float(atom[key]['echo'])) < 1e-10
        assert abs(float(ion[key]['avg']) - float(ion2[key]['avg_ptm'])) < 1e-10
        assert abs(float(atom[key]['avg']) - float(atom2[key]['avg'])) < 1e-10
        assert all(0 < float(q[key]['avg']) <= 1 for q in (ion, atom))
    schedules = [json.loads(s) for s in (D/'neutral/four/schedules.jsonl').read_text().splitlines()]
    assert len(schedules) == 65
    assert {(r['id'], r['scheme']) for r in schedules} == {(i,s) for i,s,p in KEYS}
    for rec in schedules:
        s = rec['scheme']
        assert len(rec['layers']) == LAYERS[s]
        segments = [z for layer in rec['layers'] for z in layer['segments']]
        assert all(z['t'] > 0 for z in segments)
        for p in RATES:
            r = atom[rec['id'],s,p]
            assert abs(sum(z['t'] for z in segments) - float(r['echo'])) < 1e-10
            assert len(segments) == int(r['segments'])
    for name,data,refs,gray in [('ion',ion,(34.65,29.10),12),('atom',atom,(10.67,8.41),8)]:
        for p, expected in zip(RATES, refs):
            a,b,c = ([float(data[i,s,p]['avg']) for i in range(12)] for s in
                     ('czzd48','zxz95','gray56'))
            wins = [sum(x>y for x,y in zip(a,other)) for other in (b,c)]
            reduction = 100*(1-(1-median(a))/(1-median(b)))
            assert wins == [12,gray] and round(reduction,2) == expected
            print(f'{name} p2={p}, 48 vs 95/56 wins {wins}, reduction vs 95 {reduction:.2f}%')
    print('Both numerical methods agree for 130 cases per platform.')


def check_ideal():
    results = records('four/replay.csv') + records('four/replay_baselines.csv')
    assert len(results) == 65
    assert {(int(r['id']),r['scheme']) for r in results} == {(i,s) for i,s,p in KEYS}
    audit = json.loads((D/'four/audit.json').read_text())
    assert (audit['targets'],audit['schedules'],audit['checked_integer_packets'],
            audit['checked_leaf_windows']) == (13,65,78,104)
    errors = [max(float(r['op_error']) for r in results if r['scheme']=='czzd48'),
              audit['max_replay_op_error']['czzd48'],
              max(float(r['ideal_op']) for r in records('four_results.csv') if r['scheme']=='czzd48')]
    assert max(errors) < 2e-14
    bounds = []
    for i in range(13):
        for s in LAYERS:
            with ZipFile(D/f'four/circuits/{i}_{s}.npz') as z:
                assert z.testzip() is None
                assert set(z.namelist()) == {'K.npy','phase.npy','target.npy','theta.npy'}
        for j in range(6):
            record = json.loads((D/f'four/leaves/{i}_{j}.json').read_text())
            rep = record['evidence']['report']
            assert rep['passed'] and record['p'] == rep['p'] == 42
            assert hashlib.sha256(bytes.fromhex(record['packet'])).hexdigest() == rep['packet_sha256']
            bounds.append(Fraction(rep['bound'])*2**42)
    assert max(bounds) < Fraction('0.052361')
    assert float(max(bounds)) == audit['max_bound_in_eta']
    print(f'Archive: 65 circuits, 78 leaf packet hashes. Max 48-call replay errors {errors}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check_four()
    check_ideal()
