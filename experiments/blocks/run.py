"""Supplementary block experiment. Run a new example or a supplied OpenQASM 2 unitary circuit."""
import argparse, json, sys
from pathlib import Path
from fractions import Fraction as F
from bounds import budget, count_depth, verify, codec, HERE
sys.path.insert(0, str(HERE.parent/'multiqubit'/'four'))
import leaves
import numpy as np
from qiskit import QuantumCircuit, qasm2, transpile
from qiskit.quantum_info import Operator

def example():
    rng=np.random.default_rng(8507)
    qc=QuantumCircuit(6)
    for k,triple in enumerate(((0,1,2),(3,4,5),(2,3,4))):
        if k!=1:
            angles=rng.uniform(-2.,2.,(10,3,3))
        for j,terms in enumerate(angles):
            for q,a in zip(triple,terms):
                qc.u(*a,q)
            qc.cx(triple[j%3],triple[(j+1)%3])
    qc.cx(1,5)
    return qc

def gates(qc):
    for step in qc.data:
        if step.operation.name=='barrier':
            continue
        yield step.operation, [qc.find_bit(q).index for q in step.qubits]

def stats(qc):
    return count_depth(qc.num_qubits,[q for _,q in gates(qc)])

def split(qc):
    pending=[]; group=set()
    for op,w in gates(qc):
        if len(group.union(w))>3:
            yield pending
            pending=[];group=set()
        pending.append((op,w));group.update(w)
    if pending:
        yield pending

def selected(block):
    return len({i for _,w in block for i in w})==3 and sum(len(w)==2 for _,w in block)>=8

def synthesize(qc,eps):
    import accelerated
    def quick(t,p,**opts):
        try:
            return accelerated.recover(t,p,plans=[(265,810),(480,1250),(800,1850)])
        except (ValueError,ArithmeticError,AssertionError):
            return accelerated.pipeline.recover(t,p,**opts)
    blocks=list(split(qc))
    m=sum(map(selected,blocks))
    p=budget(m,eps)
    records=[]; steps=[]; cache={}
    out=QuantumCircuit(qc.num_qubits)
    out.global_phase=qc.global_phase
    for block in blocks:
        if not selected(block):
            for op,w in block:
                out.append(op,w)
                steps.append(dict(gate=op.name,wires=w))
            continue
        wires=sorted({i for _,q in block for i in q})
        local=QuantumCircuit(3)
        for op,w in block:
            local.append(op,[wires.index(i) for i in w])
        A=Operator(local).data
        key=A.tobytes()
        if key not in cache:
            rec=leaves.leaf(A,p,quick)
            rec={k:rec[k] for k in ('p','packet','target','phase')}
            rec['matrix']=[[[z.real,z.imag] for z in row] for row in A]
            cache[key]=len(records)
            records.append(rec)
        idx=cache[key]; rec=records[idx]
        steps.append(dict(packet_id=idx,wires=wires))
        cols,d=codec.reconstruct(codec.decode(bytes.fromhex(rec['packet'])))
        W=np.array([[complex(x/d,y/d) for x,y in row] for row in zip(*cols)])
        out.unitary(W,wires)
        out.global_phase+=np.angle(complex(*rec['phase']))
    report=dict(qubits=qc.num_qubits,epsilon=str(eps),M=m,p=p,steps=steps,packets=records)
    report['CZZD']=verify(report)
    return report,out

def residual(a,b):
    # The norm is a double precision diagnostic and uses the retained phase.
    A=Operator(a).data;B=Operator(b).data
    phi=np.angle(np.vdot(B,A))
    return dict(raw=float(np.linalg.norm(A-B,2)),aligned=float(np.linalg.norm(A-np.exp(1j*phi)*B,2)))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input',type=Path,help='Unitary OpenQASM 2 circuit. Default uses seed 8507.')
    parser.add_argument('--epsilon',type=F,default=F(1,10**8))
    parser.add_argument('--bqskit',action='store_true')
    parser.add_argument('--out',type=Path,required=True,help='New directory')
    opts=parser.parse_args()
    src=qasm2.load(opts.input,custom_instructions=qasm2.LEGACY_CUSTOM_INSTRUCTIONS) if opts.input else example()
    if src.num_clbits or src.parameters or any(op.name in ('measure','reset','initialize','delay','store') for op,_ in gates(src)):
        parser.error('Supply a unitary circuit with numeric parameters and no classical registers.')
    if opts.out.exists():
        parser.error('Use a fresh output directory.')
    opts.out.mkdir(parents=True)
    def basis(level):
        return transpile(src,basis_gates=['u','cx'],optimization_level=level,seed_transpiler=8507)
    fixed=basis(0)
    (opts.out/'basis.qasm').write_text(qasm2.dumps(fixed))
    report,out=synthesize(fixed,opts.epsilon)
    report['input']=str(opts.input.name) if opts.input else 'synthetic example, seed 8507'
    report['basis_phase']=float(fixed.global_phase)
    report['initial']=stats(fixed)
    comparators={'Qiskit':basis(3)}
    if opts.bqskit:
        import bqskit
        from bqskit.ext import qiskit_to_bqskit,bqskit_to_qiskit
        alt=bqskit.compile(qiskit_to_bqskit(fixed),optimization_level=1,max_synthesis_size=3,
                           synthesis_epsilon=float(opts.epsilon),seed=8507,num_workers=1)
        comparators['BQSKit']=bqskit_to_qiskit(alt)
    for name,circuit in comparators.items():
        report[name]=stats(circuit)
        (opts.out/(name+'.qasm')).write_text(qasm2.dumps(circuit))
    if src.num_qubits<=8:
        report['norms64']={k:residual(src,v) for k,v in dict(comparators,CZZD=out).items()}
    (opts.out/'run.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k not in ('packets','steps')})
if __name__=='__main__':
    main()
