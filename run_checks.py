"""Check CZZD inputs, run small examples, or inspect local experiment results. Python 3.10+."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, json, os, shutil, subprocess, sys
from time import monotonic

ROOT = Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def lean_report():
    d=ROOT/'lean'
    audit=d/'rebuilt/audit'
    if not (audit/'summary.json').is_file():
        print('Skipping Lean audit. Run sh lean/rebuild.sh to generate it.')
        return
    info=json.loads((audit/'summary.json').read_text())
    if set(info['kernel_dependencies']) != {'propext','Classical.choice','Quot.sound'}:
        raise ValueError('Unexpected dependencies')
    for name,digest in info['sources_sha256'].items():
        if sha(d/name)!=digest:
            raise ValueError('Source mismatch: '+name)
    rows=(audit/'index.tsv').read_text().splitlines()[1:]
    if len(rows)!=info['public_theorems'] or len(list((d/'SU8').glob('*.lean')))!=info['modules']:
        raise ValueError('Theorem index mismatch')
    replay=(audit/'replay.txt').read_text().splitlines()
    if 'PASS SU8.PhysicalAudit.matrix8_exact' not in replay or 'PASS SU8.PhysicalAudit.physical_coverage' not in replay:
        raise ValueError('Incomplete replay log')
    print('PASS source hashes and saved Lean audit,',info['modules'],'modules,',len(rows),'public declarations')

def command(directory, args, *, capture=False, quiet=False):
    print('>',directory.name, ' '.join(map(str,args)),flush=True)
    result=subprocess.run(args,cwd=directory,check=True,stdout=subprocess.PIPE if capture or quiet else None,text=True)
    if quiet:
        print(result.stdout.strip().splitlines()[-1])
    return result.stdout

def py(directory,script,*args,stdlib=True,**options):
    return command(directory,[sys.executable,'-BS' if stdlib else '-B',script,*args],**options)

def quick():
    c=ROOT/'checks'
    py(c,'check_mux_counts.py',quiet=True)
    for name in ('certify', 'crosscheck', 'proxy'):
        output=py(c/'certificate',name+'.py',capture=True)
        if not json.loads(output):
            raise ValueError('Empty certificate: '+name)
        print('PASS',name)
    py(ROOT/'experiments/hardware','check.py','--inputs')
    lean_report()

def deep():
    e=ROOT/'experiments'
    py(e/'compiler','check.py','--packets','--deep',stdlib=False)
    py(args.hardware_dir,'check.py')
    py(args.hardware_dir,'bootstrap.py',stdlib=False)
    py(args.hardware_dir/'three/full_heis','check_packet.py',stdlib=False)
    py(args.multiqubit_dir,'check.py')
    py(args.multiqubit_dir/'four','audit.py',stdlib=False)

def smoke(workspace):
    e=workspace/'experiments'
    command(e/'compiler',['sh','engine/build.sh'])
    for sub in ('compiler','hardware','multiqubit'):
        py(e/sub,'run.py','smoke',stdlib=False)
    d=workspace/'block-run'
    py(e/'blocks','run.py','--out',str(d),stdlib=False)
    py(e/'blocks','bounds.py',str(d/'run.json'))

def redraw(workspace):
    e=workspace/'experiments'
    shutil.copytree(ROOT/'experiments/compiler/results',e/'compiler/results',dirs_exist_ok=True)
    shutil.copytree(args.hardware_dir,workspace/'simulation',ignore=shutil.ignore_patterns('maps','.cache','.mpl-cache'))
    for directory,script,rel in [(e/'compiler','generate_fig4.py','results/figures/fig4_compiler_benchmark'),
                                 (workspace/'simulation','plot.py','figures/fig5_hardware_fidelity')]:
        py(directory,script,stdlib=False)
        path=directory/(rel+'.png')
        print(path.name, sha(path))
        if args.save_plots:
            args.save_plots.mkdir(exist_ok=True,parents=True)
            for f in path.parent.glob(path.stem+'.*'):
                shutil.copyfile(f,args.save_plots/f.name)

if __name__=='__main__':
    if sys.version_info<(3,10) or not __debug__:
        raise SystemExit('Use Python >=3.10 with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('task',choices=['quick','deep','smoke','plots','all'],nargs='?',default='quick')
    parser.add_argument('--save-plots',type=Path)
    parser.add_argument('--hardware-dir',type=Path,default=ROOT/'rerun-three',
                        help='Directory created by experiments/hardware/run.py full --out DIR')
    parser.add_argument('--multiqubit-dir',type=Path,default=ROOT/'rerun-four',
                        help='Directory created by experiments/multiqubit/run.py fresh --out DIR')
    args=parser.parse_args()
    t=monotonic()
    os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1',
                      MKL_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1',MPLBACKEND='Agg')
    if args.task in ('all','quick'):
        quick()
    if args.task in ('all','plots','deep'):
        if not (ROOT/'experiments/compiler/results/benchmark_stats.csv').is_file():
            parser.error('Run experiments/compiler/run.py all first.')
        if not (args.hardware_dir/'three/main.csv').is_file():
            parser.error('Supply the full hardware run with --hardware-dir.')
    if args.task in ('all','deep'):
        if not (args.multiqubit_dir/'four/audit.json').is_file():
            parser.error('Supply the four-qubit run with --multiqubit-dir.')
        deep()
    if args.task in ('all','smoke','plots'):
        with TemporaryDirectory(prefix='SU8-') as tmp:
            work=Path(tmp)
            os.environ['MPLCONFIGDIR']=str(work/'mpl')
            shutil.copytree(ROOT/'experiments',work/'experiments',ignore=shutil.ignore_patterns('__pycache__','*.so','*.dylib','*.pyc','_work','results'))
            if args.task in ('all','smoke'):
                smoke(work)
            if args.task in ('all','plots'):
                redraw(work)
    print('PASS',args.task,round(monotonic()-t,2),'s')
