"""Serial baseline functions from experiments_R3/baselines/serial.py.

Zero-indexed MSB wire order on disk. Qiskit uses the opposite endianness.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS',
          'MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[k]='1'
import csv, json, sys, time, platform, collections
from pathlib import Path
import numpy as np
import scipy
from scipy.linalg import cossin, schur
import qiskit
from qiskit import QuantumCircuit
from qiskit.synthesis import qs_decomposition, two_qubit_cnot_decompose
from qiskit.synthesis.unitary.qsd import two_qubit_decompose_up_to_diagonal
from qiskit.quantum_info import Operator

HERE=Path(__file__).resolve().parent
EDGES=((0,1),(0,2),(1,2))
I=np.eye(2,dtype=complex)
H=np.array([[1,1],[1,-1]],complex)/np.sqrt(2.)
Z=np.array([1.,-1.])
ZSTEP=np.diag(np.exp(-1j*(np.pi/4)*Z))
SIGNS=np.array([[(-1)**((b>>(2-i))^(b>>(2-j))) for b in range(8)] for i,j in EDGES])
GRAY=(0,1,3,2)
WALSH=np.array([[(-1)**((b&g).bit_count()) for b in range(4)] for g in GRAY])/4.

def demux(u,v):
    """diag(u,v) = (I x a) UCRz(r) (I x b), Qiskit angles."""
    t,a=schur(u@v.conj().T,output='complex')
    r=-np.angle(np.diag(t))
    b=np.exp(-.5j*r[:,None])*(a.conj().T@v)
    return a,r,b

def conventional_qsd(u):
    """Shende-Bullock-Markov CSD QSD for 8x8 with both optimizations."""
    (p,q),ang,(r,s)=cossin(u,p=4,q=4,separate=True)
    # A.1: the closing CZ on control 1 in the Gray Ry anticommutes with Y
    # on its active sector and can be absorbed in the lower output block.
    a,z_out,b=demux(p,q@np.diag([1.,1.,-1.,-1.]))
    c,z_in,d=demux(r,s)
    qc=QuantumCircuit(3)
    # A.2: each rolled diagonal commutes with the next controlled rotation.
    carry=np.eye(4,dtype=complex)
    for block,kind,theta in ((d,'z',z_in),(c,'y',2*ang),(b,'z',z_out)):
        carry,new=two_qubit_decompose_up_to_diagonal(block@carry)
        qc.compose(QuantumCircuit._from_circuit_data(new),[0,1],inplace=True)
        for j,x in enumerate(WALSH@theta):
            if kind=='z':
                qc.rz(x,2)
                qc.cx(j%2,2)
            else:
                qc.ry(x,2)
                if j<3: qc.cz(j%2,2)
    qc.compose(two_qubit_cnot_decompose(a@carry),[0,1],inplace=True)
    return qc

def emit(qc):
    """Chronological local layers and one +pi/4 ZZ per CZ-equivalent."""
    phase=np.exp(1j*float(qc.global_phase))
    local=[]
    theta=[]
    wires=[I]*3
    def flush():
        nonlocal phase,wires
        for i,v in enumerate(wires):
            # retain global phase while placing the local matrices in SU(2)
            f=np.exp(.5j*np.angle(np.linalg.det(v)))
            phase*=f
            wires[i]=v/f
        local.append(np.kron(wires[0],np.kron(wires[1],wires[2])))
        wires=[I]*3
    for g in qc.data:
        ix=[2-qc.find_bit(w).index for w in g.qubits]
        if len(ix)==1:
            k=ix[0]
            wires[k]=g.operation.to_matrix()@wires[k]
            continue
        name=g.operation.name
        if name not in ('cx','cz'): raise RuntimeError(name)
        a,b=ix
        if name=='cx': wires[b]=H@wires[b]
        # CZ = exp(i*pi/4) exp(-i*pi*(Za+Zb)/4) exp(i*pi*ZaZb/4).
        wires[a]=ZSTEP@wires[a]
        wires[b]=ZSTEP@wires[b]
        phase*=np.exp(.25j*np.pi)
        flush()
        theta.append(np.eye(3)[EDGES.index(tuple(sorted(ix)))]*(.25*np.pi))
        if name=='cx': wires[b]=H
    flush()
    return dict(local=np.array(local),theta=np.array(theta).reshape(-1,3),phase=phase)

def replay(local,theta,phase):
    w=local[0]
    for x,v in zip(theta,local[1:]): w=v@(np.exp(1j*x@SIGNS)[:,None]*w)
    return w*phase

def solve(u,method):
    start=time.perf_counter()
    qc=qs_decomposition(u) if method=='zxz' else conventional_qsd(u)
    secs=time.perf_counter()-start
    check=Operator(qc).data
    rawerr=np.linalg.norm(check-u,2)
    packet=emit(qc)
    w=replay(**packet)
    replayerr=np.linalg.norm(w-check,2)
    err=np.linalg.norm(w-u,2)
    if not (replayerr<1e-12 and err<1e-8):
        raise ValueError((method,rawerr,replayerr,err))
    ng=qc.count_ops()
    return packet,dict(method=method,ncx=ng.get('cx',0),ncz=ng.get('cz',0),
                       depth=len(packet['theta']),n1q=len(qc.data)-len(packet['theta']),
                       raw_op=float(rawerr),export_op=float(replayerr),target_op=float(err),
                       synth_s=secs)

