"""QIS66 v2. Finite SU(8) selection, signed recovery, packet and audit tools."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from fractions import Fraction as F
from time import perf_counter

from qis66 import (read, rat, txt, precision, validate, issue, plan as _v1plan,
                   verify as verify_v1)
from packet_v2 import (VERSION, cost as frame_cost, pack, unpack, require,
                       from_v1, local_packets, inspect_packet, pack_fields)

os.environ.setdefault("AUTHOR_QIS_EXACT_ENGINE", "calcium")


def verify(blob, target, epsilon, radius=0):
    """Bind both an integer column simulation and a reverse grid check to the request."""
    from independent import verify as check_columns
    p = validate(target, epsilon, radius)
    word = unpack(blob, p)
    report = check_columns(blob, target, epsilon, radius)
    from author_qis.certificate_complete import (_canonical_from_original,
            verify_complete_author_certificate)
    from research_qis.certify import encode_matrix, frobenius_squared, reconstruct, sqrt_upper
    grid = _canonical_from_original(target, p)
    cert = dict(schema='qis-a-rational-certificate-v1', target=target,
        tolerance=txt(rat(epsilon)), input_error=txt(rat(radius)), circuit=word,
        canonical_input=encode_matrix(grid), canonical_input_error=txt(F(140, grid[2])))
    proof = verify_complete_author_certificate(cert)
    direct = sqrt_upper(frobenius_squared(reconstruct(word), grid), p+17) + F(140, grid[2])
    require(direct == rat(report['bound']), "forward verifiers disagree")
    require(proof['passed'] and rat(proof['source_operator_norm_bound']) <=
            F(3, 1 << (p+2)) < rat(epsilon), "reverse budget failed")
    report.update(proof=proof, issue=issue(word))
    return report


def cost(p):
    return dict(frame_cost(p), max_cayley_steps=20481, origin_tests=1, short_perturbations=1,
                projection_degree=1296, quotient_degree=648,
                max_output_roots=648, max_projective_candidates=1944,
                max_right_degree=3, max_logical_groups=17,
                synthesis_error_bound=txt(F(3, 1 << (p+2))))


def plan(epsilon, blocks, distinct):
    data = _v1plan(epsilon, blocks, distinct)
    single = cost(precision(rat(epsilon)/blocks))
    data.update(per_distinct_block=single, cache_bytes=distinct*single['packet_bytes'],
                cache_payload_bytes=distinct*single['payload_bytes'])
    return data


def _notify(progress, event, **data):
    if progress:
        progress(event, data)


def _setup(target, epsilon, radius, progress):
    from selector.proxy import proxy
    from selector.regular import regularize
    from selector.forms import frame
    p = validate(target, epsilon, radius)
    start = perf_counter()
    P, pinfo = proxy(target, p, radius)
    V, reg = regularize(P, p)
    f = frame(V)
    data = dict(proxy=pinfo, regularity=reg, setup_s=perf_counter()-start)
    _notify(progress, 'chart_ready', path=reg['path'], frame_bits=f.scale.bit_length()-1)
    return V, f, data


def _write_psi(path, psi):
    if path is not None:
        Path(path).write_text(''.join(hex(c)+'\n' for c in psi), encoding='ascii')


def _read_psi(path):
    rows = Path(path).read_text(encoding='ascii').splitlines()
    require(len(rows) == 649, "expected 649 signed hexadecimal coefficients")
    out = [int(x, 16) for x in rows]
    require(out[-1] > 0 and rows == [hex(x) for x in out], "noncanonical Psi")
    return out


def project(target, epsilon, radius=0, *, save_psi=None, progress=None):
    """Build the full resultant. Return certificates plus the working data."""
    from selector.elimination import eliminate
    start = perf_counter()
    V, f, data = _setup(target, epsilon, radius, progress)
    forms, psi, stats = eliminate(f, progress)
    _write_psi(save_psi, psi)
    data.update(elimination=stats, project_s=perf_counter()-start)
    return V, f, forms, psi, data


def _intervals(witness):
    return [F(int(a, 16), int(b, 16)) for a,b in witness['z_interval']]


def _recover_box(target, epsilon, V, x, y, radius):
    """Retry an undecided high-precision interval computation once."""
    from selector.quickword import compile_box
    try:
        return compile_box(target, epsilon, V, x, y, radius)
    except (ValueError, ArithmeticError) as exc:
        p = precision(epsilon)
        if p <= 34:
            raise
        blob, report = compile_box(target, epsilon, V, x, y, radius, working_bits=24*p+1024)
        report['interval_retry'] = dict(previous_bits=max(1024,8*p+768), reason=str(exc)[:160])
        return blob, report


def _lifted(target, epsilon, radius, V, f, psi, data, p, progress):
    """Search regular boxes. A miss is inconclusive, even for a simple z."""
    from selector.isolate import intervals, verify_interval
    from selector.lift import lift, replay
    start = perf_counter()
    # Extra separation for nearly degenerate spectra after perturbation.
    bits = max(192, p+144) if not data['regularity']['step'] else max(288, 5*p+150)
    probes, boxes, errors = 0, 0, []
    for lo, hi in intervals(psi, bits):
        probes += 1
        if lo == hi:
            # Try to enclose a dyadic root strictly inside a proof box.
            margin = F(1, 1 << (bits+2))
            lo, hi = lo-margin, hi+margin
            if not verify_interval(psi, lo, hi, bits):
                continue
        box = lift(f, lo, hi, bits)
        if box is None:
            continue
        x, y, witness = box
        require(replay(f, witness) == (x,y), "physical box replay failed")
        require(verify_interval(psi, lo, hi, bits), "projection interval replay failed")
        boxes += 1
        _notify(progress, 'physical_box', probes=probes, bits=bits)
        try:
            blob, report = _recover_box(target, epsilon, V, x, y, radius)
        except (OSError, ArithmeticError, ValueError, subprocess.SubprocessError) as exc:
            # In particular, a midpoint in a singular CSD chart is not evidence
            # that the exact lift cannot be recovered.
            errors.append(str(exc)[:200])
            _notify(progress, 'proposal_rejected', reason=errors[-1])
            continue
        data.update(selection=dict(probes=probes, certified_boxes=boxes,
                     box=witness, rejected=errors, lift_and_recovery_s=perf_counter()-start))
        return blob, report
    data['inconclusive_pass'] = dict(probes=probes, certified_boxes=boxes, rejected=errors)
    return None


def _finite(target, epsilon, radius, p, progress, algebraic, save_psi, hint):
    from selector.elimination import digest
    if hint is not None:
        # A hint can only propose an interval. It never authorizes an output.
        V, f, data = _setup(target, epsilon, radius, progress)
        psi = _read_psi(hint)
        data['hint_sha256'] = digest(psi)
        result = _lifted(target, epsilon, radius, V, f, psi, data, p, progress)
        if result:
            blob, report = result
            report.update(route='hint_checked_box', finite=data)
            return blob, report
        _notify(progress, 'hint_missed')
    V, f, forms, psi, data = project(target, epsilon, radius,
                                    save_psi=save_psi, progress=progress)
    result = None if algebraic else _lifted(target, epsilon, radius, V, f, psi, data, p, progress)
    if result is None:
        # This path also handles singular roots and input lines at infinity.
        from selector.fibers import solve_quotient
        from selector.recover import compile_selected
        _notify(progress, 'exact_sections_started')
        t, y, selection = solve_quotient(forms, psi)
        data['selection'] = selection
        result = compile_selected(target, epsilon, V, f.axis(t, y), y,
                                  radius, progress=progress)
    blob, report = result
    report['finite'] = data
    return blob, report


def _shortcuts(target, epsilon, radius, p, progress):
    """Verified special cases and a bounded physical-axis prepass."""
    def attempt(blob, name):
        try:
            info = verify(blob, target, epsilon, radius)
            info['route'] = name
            return blob, info
        except (ArithmeticError, ValueError):
            return None
    for sign in (0, 1):
        result = attempt(pack_fields(sign, [-(1 << (p+8))]+[0]*65, p), 'scalar')
        if result:
            return result
    for blob in local_packets(target, p):
        result = attempt(blob, 'checked_tensor')
        if result:
            return result
    from selector.prepass import candidates
    from selector.lift import replay
    V, f, data = _setup(target, epsilon, radius, progress)
    bits = max(192, p+144) if not data['regularity']['step'] else max(288, 5*p+150)
    for x, y, witness in candidates(f, bits):
        require(replay(f, witness) == (x,y), "prepass box mismatch")
        try:
            blob, info = _recover_box(target, epsilon, V, x, y, radius)
        except (ArithmeticError, ValueError, OSError, subprocess.SubprocessError) as exc:
            _notify(progress, 'proposal_rejected', reason=str(exc)[:200])
            continue
        data.update(selection=dict(box=witness))
        info.update(route='prepass_checked_box', finite=data)
        return blob, info
    _notify(progress, 'shortcuts_missed')
    return None


def compile_target(target, epsilon='1e-8', radius=0, *, mode='finite',
                   progress=None, save_psi=None, hint=None):
    """Compile one response. 'finite' runs elimination even on scalar inputs."""
    require(mode in ('finite', 'algebraic', 'auto'), 'unsupported compiler mode')
    require(not (hint and (mode != 'finite' or save_psi)), 'hints require finite without --save-psi')
    require(not (save_psi and mode == 'auto'), 'use finite or algebraic to save Psi')
    start = perf_counter()
    p = validate(target, epsilon, radius)
    result = _shortcuts(target, epsilon, radius, p, progress) if mode == 'auto' else None
    blob, report = result or _finite(target, epsilon, radius, p, progress,
                                    mode == 'algebraic', save_psi, hint)
    report.update(requested_mode=mode, elapsed_s=perf_counter()-start)
    return blob, report


def compile_oracle(oracle, epsilon='1e-8', **kwargs):
    p = precision(epsilon)
    reply = oracle(p+37)
    blob, report = compile_target(reply['target'], epsilon, reply['input_error'], **kwargs)
    report['request'] = dict(query_bits=p+37, queries=1)
    return blob, report


def upgrade(blob, target, epsilon, radius=0):
    verify_v1(blob, target, epsilon, radius)
    new = from_v1(blob, precision(epsilon))
    info = verify(new, target, epsilon, radius)
    info['route'] = 'verified_v1_upgrade'
    return new, info


def audit(blob, target, epsilon, report, radius=0, *, progress=None):
    """Recompute elimination, root, physical lift, and decoded packet from inputs."""
    from selector.isolate import verify_interval
    from selector.lift import replay
    check = verify(blob, target, epsilon, radius)
    for key in ('p', 'tolerance', 'input_error', 'bound', 'packet_sha256'):
        require(report[key] == check[key], 'report disagreement: '+key)
    finite = report.get('finite', {})
    require('box' in finite.get('selection', {}), 'no box in this route, use verify')
    if report['route'] == 'prepass_checked_box':
        V, f, computed = _setup(target, epsilon, radius, progress)
        for key in ('proxy', 'regularity'):
            require(finite[key] == computed[key], 'prepass audit failed: '+key)
        x, y = replay(f, finite['selection']['box'])
        regenerated, _ = _recover_box(target, epsilon, V, x, y, radius)
        require(regenerated == blob, 'prepass recovery produced different bytes')
        return dict(passed=True, certificate='physical box and packet only',
                    packet_sha256=check['packet_sha256'], bound=check['bound'])
    new_V, f, _, psi, computed = project(target, epsilon, radius, progress=progress)
    for key in ('proxy', 'regularity'):
        require(finite[key] == computed[key], 'regularization audit failed: '+key)
    expected = computed['elimination']
    if 'hint_sha256' in finite:
        require(finite['hint_sha256'] == expected['quotient_sha256'], 'hint is not this projection')
    else:
        for key in ('projection_degree', 'projection_sha256', 'quotient_degree',
                    'quotient_bits', 'quotient_sha256'):
            require(finite['elimination'][key] == expected[key], 'projection audit failed: '+key)
    witness = finite['selection']['box']
    lo, hi = _intervals(witness)
    require(verify_interval(psi, lo, hi, witness['bits']), 'projected root audit failed')
    x,y = replay(f, witness)
    regenerated, _ = _recover_box(target, epsilon, new_V, x, y, radius)
    require(regenerated == blob, 'repeated recovery produced different bytes')
    return dict(passed=True, certificate='recomputed finite box and packet', p=check['p'],
                bound=check['bound'], packet_sha256=check['packet_sha256'],
                quotient_sha256=expected['quotient_sha256'])


def _show(obj):
    # All mathematical integers in the public certificates have text encodings.
    return json.dumps(obj, indent=2, sort_keys=True, allow_nan=False)+'\n'


def _files(args):
    writes = [getattr(args, k, None) for k in ('output', 'report', 'save_psi')]
    reads = [getattr(args, k, None) for k in ('packet','target','evidence','hint')]
    used = [f.resolve() for f in reads if f]
    for f in writes:
        if f:
            require(f.resolve() not in used, "choose separate output paths")
            used.append(f.resolve())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='cmd', required=True)
    for name in ('cost','plan','compile','verify','decode','inspect','pulses',
                 'upgrade','project','audit'):
        cli = commands.add_parser(name)
        if name not in ('inspect','decode'):
            cli.add_argument('--epsilon', required=True)
        if name == 'plan':
            cli.add_argument('--blocks', type=int, required=True)
            cli.add_argument('--distinct', type=int, required=True)
        if name not in ('cost','plan','inspect','decode'):
            cli.add_argument('target', type=Path)
            cli.add_argument('--input-error', default='0')
        if name in ('inspect','decode','verify','pulses','upgrade','audit'):
            cli.add_argument('packet', type=Path)
        if name in ('compile','upgrade'):
            cli.add_argument('-o','--output', type=Path, required=True)
        if name in ('compile','project','audit'):
            cli.add_argument('--progress', action='store_true')
        if name in ('compile','project'):
            cli.add_argument('--save-psi', type=Path, required=name=='project',
                             help='write the 649 constant-first hexadecimal coefficients')
        if name == 'compile':
            cli.add_argument('--mode', choices=('finite','algebraic','auto'), default='finite')
            cli.add_argument('--hint', type=Path, help='try cached Psi as an untrusted seed')
        if name == 'audit':
            cli.add_argument('evidence', type=Path)
        if name == 'pulses':
            cli.add_argument('--track-phase', action='store_true')
        cli.add_argument('--report', type=Path)
    args = parser.parse_args()
    _files(args)
    def tell(event, data):
        print(event, str(data)[:240], file=sys.stderr, flush=True)
    progress = tell if getattr(args, 'progress', False) else None
    cmd = args.cmd
    if cmd in ('inspect','decode'):
        raw = args.packet.read_bytes()
        info = inspect_packet(raw)
        if cmd == 'decode':
            info.update(issue=issue(unpack(raw)))
    elif cmd == 'plan':
        info = plan(args.epsilon, args.blocks, args.distinct)
    elif cmd == 'cost':
        info = cost(precision(args.epsilon))
    else:
        target, eps, radius = read(args.target), args.epsilon, args.input_error
        if cmd == 'compile':
            raw, info = compile_target(target, eps, radius, mode=args.mode, progress=progress,
                                       save_psi=args.save_psi, hint=args.hint)
        elif cmd == 'project':
            info = project(target, eps, radius, progress=progress, save_psi=args.save_psi)[-1]
        else:
            raw = args.packet.read_bytes()
            if cmd == 'audit':
                info = audit(raw, target, eps, read(args.evidence), radius, progress=progress)
            elif cmd == 'upgrade':
                raw, info = upgrade(raw, target, eps, radius)
            else:
                info = verify(raw, target, eps, radius)
                if cmd == 'pulses':
                    from pulse_plan import fold
                    word, schedule = fold(unpack(raw), tracked=args.track_phase)
                    info.update(schedule=schedule, issue=issue(word))
        if cmd in ('compile','upgrade'):
            args.output.write_bytes(raw)
    if args.report:
        args.report.write_text(_show(info), encoding='utf-8')
        if 'passed' in info:
            info = {k:info[k] for k in ('passed','route','p','packet_bytes',
                    'A_count','bound','elapsed_s','packet_sha256') if k in info}
    print(_show(info), end='')


if __name__ == '__main__':
    try:
        main()
    except (ArithmeticError, ValueError, KeyError, TypeError, OSError) as exc:
        sys.exit(f'QIS66 v2: {exc}')

