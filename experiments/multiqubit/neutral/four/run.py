"""Four-qubit neutral-atom echo simulation in an orthonormal Pauli basis."""
import os
for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

from functools import lru_cache, reduce
from itertools import combinations, product
from pathlib import Path
import csv
import json
import time
import numpy as np

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent.parent / 'four' / 'circuits'
A = np.pi / 4
PAULI = np.array([np.eye(2), [[0,1],[1,0]], [[0,-1j],[1j,0]], np.diag([1,-1])], complex)
I, X, Y, Z = PAULI
EDGES = list(combinations(range(4), 2))
PATTERNS = np.array([[1,1,1],[-1,-1,1],[-1,1,-1],[1,-1,-1]])
SHIFTS = np.array(list(product([0,1,-1], repeat=3)))
CASES = [(.0008,.5), (.005,.5), (.005,0.), (.005,2.)]
CUTOFF = 1.e-13


def tensor(operators):
    return reduce(np.kron, operators)


@lru_cache(None)
def basis(n):
    return np.stack([tensor(PAULI[list(letters)]).reshape(-1)
                     for letters in product(range(4), repeat=n)]) / np.sqrt(2**n)


def ptm(U):
    B = basis(len(U).bit_length()-1)
    mat = B.conj() @ np.kron(U, U.conj()) @ B.T
    assert abs(mat.imag).max() < 1.e-13
    return np.ascontiguousarray(mat.real)


def calibrated_gamma(p2, kappa):
    # Solve for Gamma_1 * t0 by bisection on the two-atom fidelity.
    lo, hi = 0., 1.
    for _ in range(60):
        x = (lo+hi)/2
        tr = 1 + np.exp(-x) + 2*np.exp(-(.5+kappa)*x)
        if (4 + tr*tr)/20 > 1-p2:
            lo = x
        else:
            hi = x
    return (lo+hi)/2


GAMMA = np.array([calibrated_gamma(*c) for c in CASES])
KAPPA = np.array([k for p,k in CASES])


def echo(row):
    """Return active wires, physical segments and post-layer local correction."""
    folded = row - 2*A*np.rint(row/(2*A))
    nonzero = np.flatnonzero(folded)
    active = tuple(sorted({q for j in nonzero for q in EDGES[j]}))
    indices = [EDGES.index(pair) for pair in combinations(active, 2)]
    coords = folded[indices] / A
    realized = np.zeros(6)
    segments = []
    if len(nonzero) == 1:
        realized[indices] = coords
        segments = [(-1 if coords[0] > 0 else 0, abs(float(coords[0])))]
    elif len(nonzero) > 1:
        assert len(active) == 3
        candidates = coords + 2*SHIFTS
        dots = candidates @ PATTERNS.T
        total = -dots.min(axis=1)
        ix = np.flatnonzero(total <= total.min() + CUTOFF)[0]
        times = (dots[ix]+total[ix])/4
        segments = [(j-1, float(dt)) for j,dt in enumerate(times) if dt > CUTOFF]
        realized[indices] = candidates[ix]
        assert abs(times @ PATTERNS - candidates[ix]).max() < 2.e-14
        u,v,w = sorted(abs(coords))
        exact = w+v-u if np.prod(coords) >= 0 else v+min(w+u, 2-w-u)
        assert abs(total[ix]-exact) < 2.e-13
    elif len(nonzero) == 0:
        assert active == ()
    # exp(i * m*pi/2 * Z_i Z_j) = i^m Z_i^m Z_j^m.
    powers = np.rint((row/A - realized)/2).astype(int)
    assert abs(row - A*(realized + 2*powers)).max() < 1.e-13
    return active, segments, powers


def correction(powers):
    local = np.stack([I]*4)
    for p,(u,v) in zip(powers,EDGES):
        if p % 2:
            local[u] = local[u] @ Z
            local[v] = local[v] @ Z
    return (1j)**int(sum(powers)), local


@lru_cache(None)
def pulse(n, flip):
    return tensor([X if j==flip else I for j in range(n)])


@lru_cache(None)
def zz_energies(n):
    return np.array([sum(s[i]*s[j] for i,j in combinations(range(n),2))
                     for s in product([1,-1], repeat=n)])


def damping(dt):
    """Each PTM has a nonzero I -> Z entry, even for kappa=0."""
    d = np.exp(-GAMMA*dt)
    c = np.exp(-(.5+KAPPA)*GAMMA*dt)
    result = np.zeros((len(CASES),4,4))
    result[:,0,0] = 1
    result[:,1,1] = result[:,2,2] = c
    result[:,3,3] = d
    result[:,3,0] = 1-d
    return result


@lru_cache(128)
def step(n, flip, dt):
    # Chronological X, physical positive ZZ, lab-frame damping, X.
    V = np.diag(np.exp(1j*A*dt*zz_energies(n)))
    F = pulse(n, flip)
    xf = ptm(F)
    R = np.stack([tensor([D]*n) for D in damping(dt)])
    return xf @ R @ ptm(V @ F), F @ V @ F


@lru_cache(None)
def grouping(active, base):
    # Reorder PTM rows so active indices are outermost. Also used for U.
    order = active + tuple(i for i in range(4) if i not in active)
    rows = np.arange(base**4).reshape((base,)*4).transpose(order).ravel()
    return rows, np.argsort(rows)


def embed_left(S, B, active, base):
    indices, inverse = grouping(active, base)
    grouped = S[...,indices,:].reshape(*S.shape[:-2],base**len(active),-1)
    return (B @ grouped).reshape(S.shape)[...,inverse,:]


def read(path):
    with np.load(path, allow_pickle=False) as f:
        return f['K'], f['theta'], f['phase'].item(), f['target']


def simulate(path):
    K, theta, phase, U = read(path)
    i, scheme = path.stem.split('_')
    assert theta.shape[0] == int(scheme[-2:]) == len(K)-1
    R = np.stack([tensor(map(ptm,K[0]))]*len(CASES))
    ideal = phase*tensor(K[0])
    schedule = []
    atom_time = duration = 0.
    count = 0
    for j, (row, local) in enumerate(zip(theta, K[1:])):
        active, segments, powers = echo(row)
        schedule.append(dict(layer=j, active=active,
                             segments=[dict(x=None if f<0 else active[f], t=dt)
                                       for f,dt in segments],
                             correction=powers.tolist()))
        n = len(active)
        if n:
            B = np.eye(4**n)
            V = np.eye(2**n)
            for flip, dt in segments:
                T,W = step(n,flip,dt)
                B, V = T @ B, W @ V
                duration += dt
                atom_time += dt*n
                count += 1
            R = embed_left(R,B,active,4)
            ideal = embed_left(ideal,V,active,2)
        scalar, localZ = correction(powers)
        blended = local @ localZ
        R = tensor(map(ptm,blended)) @ R
        ideal = scalar*tensor(blended) @ ideal
    ideal_op = float(np.linalg.norm(ideal-U,2))
    assert ideal_op < 1.e-10, (path, ideal_op)
    expected = ptm(U)
    process = np.sum(expected*R, axis=(1,2))/256
    avg = (1+16*process)/17
    defects = abs(R[:,0,:] - np.eye(256)[0]).max(axis=1)
    assert max(defects)<1.e-11 and min(avg)>0 and max(avg)<=1+1.e-12
    rows = [dict(id=int(i),scheme=scheme,p2=p,kappa=k,avg=avg[h],process=process[h],
                 echo=duration,segments=count,layers=len(theta),atom_time=atom_time,
                 gamma1_t0=GAMMA[h],tp_defect=defects[h],ideal_op=ideal_op)
            for h,(p,k) in enumerate(CASES)]
    return rows, dict(id=int(i),scheme=scheme,layers=schedule)


def selftest():
    for n in (2,3):
        for flip in (-1,0,1):
            R,V = step(n,flip,1.)
            fe = np.sum(R*ptm(V),axis=(1,2))/(4**n)
            expect = np.array([(1-1.25*p)**(n/2) for p,k in CASES])
            assert np.max(abs(fe-expect)) < 1.e-13
    # Check a three-wire, sign-mixed echo by literal Kraus propagation.
    rng = np.random.default_rng(9534)
    state = rng.normal(size=8) + 1j*rng.normal(size=8)
    state /= np.linalg.norm(state)
    rho = np.outer(state,state.conj())
    B = basis(3)
    S = np.stack([B.conj() @ rho.ravel()]*len(CASES))
    literal = np.stack([rho]*len(CASES))
    for flip,dt in [(-1,.32),(0,.27),(1,.08),(2,.51)]:
        T,_ = step(3,flip,dt)
        S = (T @ S[...,None])[...,0]
        F = pulse(3,flip)
        V = np.diag(np.exp(1j*A*dt*zz_energies(3)))
        for h,(p,k) in enumerate(CASES):
            d = np.exp(-GAMMA[h]*dt)
            z = (1-np.exp(-k*GAMMA[h]*dt))/2
            L = [np.diag([1,np.sqrt(d)]), np.array([[0,np.sqrt(1-d)],[0,0]])]
            H = [np.sqrt(1-z)*I,np.sqrt(z)*Z]
            literal[h] = V @ F @ literal[h] @ F @ V.conj().T
            for q in range(3):
                ops = [tensor([b @ a if j==q else I for j in range(3)])
                       for a,b in product(L,H)]
                literal[h] = sum(O @ literal[h] @ O.conj().T for O in ops)
            literal[h] = F @ literal[h] @ F
    residual = float(abs((S @ B).reshape(-1,8,8) - literal).max())
    assert residual < 1.e-13
    print('Kraus check',residual,flush=True)


def main():
    t = time.perf_counter()
    selftest()
    files = sorted(INPUT.glob('*.npz'), key=lambda f:(int(f.stem.split('_')[0]),f.stem))
    assert len(files)==65
    output = []
    with (HERE/'schedules.jsonl').open('w') as f:
        for path in files:
            rows, sched = simulate(path)
            output.extend(rows)
            f.write(json.dumps(sched,separators=(',',':'))+'\n')
            print(path.stem,rows[0]['segments'],rows[0]['echo'],
                  *(r['avg'] for r in rows),flush=True)
    assert len(output)==260
    with (HERE/'main.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=list(output[0]))
        w.writeheader()
        w.writerows(output)
    print('max ideal error',max(r['ideal_op'] for r in output))
    print('max TP defect',max(r['tp_defect'] for r in output))
    print('seconds', time.perf_counter()-t)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
