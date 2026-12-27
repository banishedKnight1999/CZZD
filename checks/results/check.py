"""Check local benchmark exports using the original v8.2 row order.

Place atom_drives.csv, timing.csv, three_qubit.csv, four_qubit.csv and
v8_2.json alongside this script before running it.
"""
import csv
import json
import math
from itertools import product
from pathlib import Path
from statistics import median, quantiles

ROOT = Path(__file__).resolve().parent
METHODS = ('qis', 'zxz', 'qsd')
FOUR = ('zxz95', 'merge94', 'kak76', 'gray56', 'czzd48')
RATES = (0.0008, 0.005)


def read(name, keys, dimensions):
    with (ROOT / name).open(encoding='utf-8', newline='') as stream:
        rows = list(csv.DictReader(stream))
    convert = {'id': int, 'scheme': str, 'p2': float}
    seen = {tuple(convert[k](r[k]) for k in keys) for r in rows}
    if len(seen) != len(rows) or seen != set(product(*dimensions)):
        raise ValueError(f'{name}: missing, repeated or unexpected records')
    return rows


def med(rows, key):
    return median(float(r[key]) for r in rows)


def costs(rows):
    return [round(med(rows, k), 2) for k in ('layers', 'angle', 'drive', 'echo')]


def summarize():
    out = {f'C.{i}': {} for i in range(2, 7)}
    drives = read('atom_drives.csv', ['id', 'scheme'], [range(100), METHODS[:2]])
    for k in ('avg', 'avg_local', 'avg_local_move', 'zone_avg', 'zone_local'):
        a, b = (med([r for r in drives if r['scheme'] == s], k) for s in METHODS[:2])
        reduction = 100 * (1 - (1 - a) / (1 - b))
        out['C.2'][k] = [round(100 * a, 3), round(100 * b, 3), round(reduction, 2)]

    timing = read('timing.csv', ['id'], [range(64)])
    starts = [int(r['first_success_start']) for r in timing]
    if starts.count(1) != 15 or max(starts) != 13:
        raise ValueError('Unexpected first-success counts')
    for k in ('local_s', 'first_success_s', 'all16_s'):
        values = [float(r[k]) for r in timing]
        q95 = quantiles(values, n=100, method='inclusive')[94]
        out['C.3'][k] = [round(x, 3) for x in (median(values), q95, max(values))]

    targets = dict.fromkeys(range(100), 'Haar')
    targets.update({502: 'QFT3', 600: 'FullHeisenberg', 503: 'Trotter',
                    500: 'Toffoli', 501: 'Fredkin'})
    rows = read('three_qubit.csv', ['id', 'scheme', 'p2'], [targets, METHODS, [0.005]])
    if any(targets[int(r['id'])] != r['target'] for r in rows):
        raise ValueError('Target labels do not match their IDs')
    for name, method in product(dict.fromkeys(targets.values()), METHODS):
        group = [r for r in rows if r['target'] == name and r['scheme'] == method]
        row = costs(group)
        for noise in ('ion', 'atom'):
            # Summarize lower and upper endpoints separately, then round outwards.
            row.extend([round(100 * med(group, noise + '_avg'), 3),
                        math.floor(100000 * med(group, noise + '_lo')) / 1000,
                        math.ceil(100000 * med(group, noise + '_hi')) / 1000])
        table = 'C.5' if name in ('Toffoli', 'Fredkin') else 'C.4'
        out[table][name + '/' + method] = row

    rows = read('four_qubit.csv', ['id', 'scheme', 'p2'], [range(12), FOUR, RATES])
    for method in FOUR:
        groups = [[r for r in rows if r['scheme'] == method and float(r['p2']) == p]
                  for p in RATES]
        if costs(groups[0]) != costs(groups[1]):
            raise ValueError(f'{method}: inconsistent circuit costs')
        out['C.6'][method] = costs(groups[0]) + [
            round(100 * med(g, noise + '_avg'), 3)
            for noise in ('ion', 'atom') for g in groups]
    return out


def main():
    reference = json.loads((ROOT / 'v8_2.json').read_text(encoding='utf-8'))
    computed = summarize()
    if reference.keys() != computed.keys():
        raise ValueError('Table list differs')
    for table, results in computed.items():
        if reference[table].keys() != results.keys():
            raise ValueError(f'{table}: row list differs')
        for key, row in results.items():
            if row != reference[table][key]:
                raise ValueError(f'{table} {key}: computed {row}, expected {reference[table][key]}')
        print(f'{table}: {len(results)} rows, {sum(map(len, results.values()))} values OK')
    print('v8.2 archived benchmarks: all five tables match')


def check_comparisons():
    with (ROOT / 'three_qubit.csv').open(encoding='utf-8') as f:
        data = {(r['scheme'], int(r['id'])): r for r in csv.DictReader(f)
                if r['target']=='Haar' and float(r['p2'])==.005}
    for platform, expected in (('ion',100),('atom',80)):
        wins = sum(float(data['qis',i][platform+'_lo']) > float(data['zxz',i][platform+'_avg'])
                   for i in range(100))
        if wins != expected:
            raise ValueError(f'{platform}: unexpected minimum-versus-average count {wins}')
        print(f'7.2 {platform}: CZZD lower endpoint above serial average for {wins}/100 targets')
    rows = read('four_qubit.csv', ['id', 'scheme', 'p2'], [range(12), FOUR, RATES])
    for model, reductions, gray in [('ion',(34.65,29.10),12), ('atom',(10.67,8.41),8)]:
        for p, expected in zip(RATES,reductions):
            avg = {(r['scheme'],int(r['id'])):float(r[model+'_avg']) for r in rows if float(r['p2'])==p}
            f, b, g = ([avg[m,i] for i in range(12)] for m in ('czzd48','zxz95','gray56'))
            counts = tuple(sum(x>y for x,y in zip(f,d)) for d in (b,g))
            delta = round(100*(1-(1-median(f))/(1-median(b))),2)
            if counts!=(12,gray) or delta!=expected:
                raise ValueError(f'{model} {p}: unexpected comparison {counts} {delta}')
            print(f'7.3 {model} p2={p}: 48 vs 95 and 56 calls, {counts[0]}/12 and {counts[1]}/12. Reduction vs 95 calls {delta:.2f}%')


if __name__ == '__main__':
    main()
    check_comparisons()
