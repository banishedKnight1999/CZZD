"""Generate and verify four-qubit circuits and noise simulations."""
from pathlib import Path
import argparse
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ENGINE = Path(os.environ.get("FOUR_R4", ROOT.parent / "compiler" / "engine")).resolve()


def smoke():
    path = ROOT / 'four/circuits/0_czzd48.npz'
    if path.is_file():
        return check_sample(path)
    # Generate just one target when no prior run is available.
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for script in ('leaves.py', 'assemble.py'):
            shutil.copy2(ROOT / 'four' / script, work)
        os.environ['FOUR_R4'] = str(ENGINE)
        sys.path.insert(0, tmp)
        import leaves
        import assemble
        (work / 'leaves').mkdir()
        (work / 'circuits').mkdir()
        leaves.compile_leaves(0)
        target = leaves.target(0)
        assemble.save(0, target, 'czzd48', assemble.czzd(0, target, False))
        check_sample(work / 'circuits/0_czzd48.npz')


def check_sample(path):
    """Recompute two rates independently in both noise models for one circuit."""
    import ion_replay as ion
    import four_ptm
    from neutral import replay as atom
    from neutral.four import run as atom_ptm
    ops, q, stats = ion.plan(*ion.load_plan(path, 4))
    assert stats['ideal_op'] < 2e-14
    prog, _ = atom.prepare(path, 4, 0, 'czzd48')
    ref_ion = four_ptm.verify(path)
    rows, _ = atom_ptm.simulate(path)
    ref_atom = {r['p2']: r['avg'] for r in rows if r['kappa'] == .5}

    for p in (.0008, .005):
        r, S = ion.evaluate(ops, q, stats, p)
        ion.direct_test(ops, q, p, S)
        a, _ = atom.evolve(prog, p)
        assert abs(a - ref_atom[p]) < 1e-10
        assert abs(r['avg'] - ref_ion[p]) < 1e-10
        print(f"target 0, 48 calls, p2={p:g}, ion={r['avg']:.12f}, atom={a:.12f} OK")


def reproduce(action, dest, jobs):
    if action == 'fresh' and not (ENGINE/'fast/accelerated.py').is_file():
        raise SystemExit("Set FOUR_R4 to the built compiler/engine directory.")
    if action != 'fresh' and not (ROOT/'four/leaves').is_dir():
        raise SystemExit('Run fresh first, then use run.py from its output directory.')
    if dest.exists():
        raise SystemExit(f"Choose a new directory. {dest} already exists.")
    dest.mkdir(parents=True)
    for folder in ('.', 'four', 'neutral', 'neutral/four'):
        (dest / folder).mkdir(exist_ok=True)
        for path in (ROOT / folder).glob('*.py'):
            shutil.copy2(path, dest / folder)

    def execute(script, *extra, capture=False):
        print(script, flush=True)
        command = [sys.executable, '-B', str(dest / script), *extra]
        proc = subprocess.run(command, cwd=dest, check=True,
                              env=dict(os.environ, FOUR_R4=str(ENGINE)),
                              stdout=subprocess.PIPE if capture else None)
        return proc.stdout

    if action == 'fresh':
        execute('four/leaves.py')
    else:
        shutil.copytree(ROOT/'four/leaves', dest/'four/leaves')
    if action in ('fresh', 'assemble'):
        execute('four/assemble.py')
        execute('four/baselines.py')
    else:
        shutil.copytree(ROOT/'four/circuits', dest/'four/circuits')
        for name in ('replay.csv', 'replay_baselines.csv'):
            shutil.copy2(ROOT/'four'/name, dest/'four')
    audit = execute('four/audit.py', capture=True)
    (dest/'four/audit.json').write_bytes(audit)
    print(audit.decode(), flush=True)
    execute('ion_replay.py')
    execute('four_ptm.py')
    execute('neutral/four/run.py')
    execute('neutral/replay.py', '--jobs', str(jobs))
    execute('check.py')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['smoke', 'noise', 'assemble', 'fresh'])
    parser.add_argument('--out', type=Path)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    if args.action == 'smoke':
        smoke()
    elif not args.out or args.jobs < 1:
        parser.error("Use --out with a new directory and --jobs of at least one.")
    else:
        reproduce(args.action, args.out.resolve(), args.jobs)
