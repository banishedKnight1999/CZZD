"""New SU(16) targets, Block-ZXZ split and p=42 certified CZZD leaves."""
import os,sys,json
from pathlib import Path
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[key]='1'
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
R4=Path(os.environ.get('FOUR_R4',ROOT/'compiler'/'engine')).expanduser().resolve()
P=42
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
sys.path[:0]=[str(R4/'fast'),str(R4/'compiler'),str(R4/'recursive')]
os.environ['SU8_CLOSURE']=str(R4/'precision')
import numpy as np
from scipy.linalg import expm,schur
from qiskit.synthesis.unitary.qsd import _block_zxz_decomp
from functools import reduce
I=np.eye(2,dtype=complex)
X=np.array([[0.,1.],[1.,0.]],complex)
Y=1j*np.array([[0.,-1.],[1.,0.]])
Z=np.diag([1.,-1.]).astype(complex)
H=(X+Z)/np.sqrt(2)
def kron(*a):return reduce(np.kron,a)
def target(i):
    if i<12:
        gen=np.random.Generator(np.random.PCG64([8327019,16,i]))
        a,b=gen.standard_normal((2,16,16))
        q,r=np.linalg.qr(a+1j*b)
        d=np.diag(r)
        u=q*(d/np.abs(d))
        u[:,-1]*=np.exp(-1j*np.angle(np.linalg.det(u)))
        return u
    assert i==12
    h=sum(kron(*[p if k in {j,(j+1)%4} else I for k in range(4)])
        for j in range(4) for p in (X,Y,Z))
    return expm(-.2j*h)
def split(A,B):
    t,V=schur(A@B.conj().T,output='complex')
    a=np.angle(np.diag(t))/2
    W=np.exp(-1j*a[:,None])*(V.conj().T@A)
    return V,a,W
def plan(U,opened):
    M,N,B,C=_block_zxz_decomp(U)
    n=len(U)//2
    L,a,D=split(M,N)
    E,b,R=split(np.eye(n),C)
    z=np.diag([(-1)**(j&3).bit_count() if opened else 1 for j in range(n)])
    F,c,G=split(D@E, z@D@B@E@z)
    return [R,G,F,L],[b,c,a]
# Leaf routines from experiments_R4/recursive/generate.py.
def check_input(target,p):
    from pipeline import proxy
    # If ||R*R-I||_F < delta and |det R - 1| < delta then
    # polar correction costs <= delta. Determinant correction of one
    # column costs <= 2*delta, giving an exact SU(8) within 3*delta.
    z=proxy.ZI
    A=[[z(r,i) for r,i in zip(a,b)] for a,b in zip(target['real_numerators'], target['imag_numerators'])]
    d=target['denominator']
    G=proxy.product(proxy.adjoint(A),A)
    defect=sum((g-z(d*d*int(i==j))).norm2() for i,row in enumerate(G) for j,g in enumerate(row))
    det=(proxy.determinant(A)-z(d**8)).norm2()
    assert defect << (2*(p+39)) < d**4
    assert det << (2*(p+39)) < d**16

def leaf(A,p,recover):
    from pipeline import make_target, codec63, mp
    from fractions import Fraction as F
    # The outer Block-ZXZ and Schur factors use float64.
    # Use an explicit nearby special-unitary reference for each child.
    with mp.workprec(2*p+240):
        U=mp.matrix(A.tolist())
        for _ in range(3): U=(U+(U.H)**(-1))/2
        ph=mp.exp(mp.j*mp.arg(mp.det(U))/8)
        T=make_target(U/ph,p)
        phase=complex(ph)
    check_input(T,p)
    blob,stats=recover(T,p,strict=True,plans=[(400,1280,False),(800,2200,True)])
    cert=codec63.verify(blob,T,F(1,1<<p),F(1,1<<(p+37)))
    assert F(cert['bound'])*(1<<p)<F(294,1000)
    cols,d=codec63.reconstruct(codec63.decode(blob))
    M=np.array([[r/d+1j*(s/d)for r,s in row]for row in zip(*cols)])
    err=float(np.linalg.norm(phase*M-A,2))
    print('leaf',cert['packet_sha256'][:8],err,stats['total_s'],flush=True)
    return dict(op='leaf',phase=[phase.real,phase.imag],p=p,target=T,packet=blob.hex(),evidence=stats,leaf_op64=err)

def compile_leaves(i):
    import accelerated
    def quick(T,p,**kwargs):
        try:
            return accelerated.recover(T,p,plans=[(265,810),(480,1250),(800,1850),(1200,2350)])
        except Exception as exc:
            print('bounded local retry',str(exc)[:250],flush=True)
            return accelerated.pipeline.recover(T,p,strict=True,plans=[(430,1300,False),(900,2500,True)])
    U=target(i)
    for opened in (True,False):
        blocks,angles=plan(U,opened)
        for j,B in enumerate(blocks):
            if not opened and j in (0,3): continue
            k=j if opened else j+3
            file=HERE/'leaves'/f'{i}_{k}.json'
            if file.exists():continue
            print('compile',i,k,flush=True)
            rec=leaf(B,P,quick)
            file.with_suffix('.writing').write_text(json.dumps(rec,separators=(',',':')))
            file.with_suffix('.writing').replace(file)
if __name__=='__main__':
    if not (R4/'fast'/'accelerated.py').is_file():
        raise SystemExit('Set FOUR_R4 to the built compiler/engine directory')
    (HERE/'leaves').mkdir(exist_ok=True)
    import traceback
    failed=[]
    for i in (list(map(int,sys.argv[1:])) or range(13)):
        try: compile_leaves(i)
        except Exception:
            traceback.print_exc()
            failed.append(i)
    if failed:
        raise SystemExit(f'Unresolved targets {failed}')
