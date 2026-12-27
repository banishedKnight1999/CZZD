"""Export unitaries as chronological four-wire single-qubit and parallel ZZ layers."""
from leaves import *
from itertools import combinations
from fractions import Fraction
from qiskit.synthesis import qs_decomposition
from qiskit.quantum_info import Operator
import codec63
import csv
EDGES=tuple(combinations(range(4),2))
SIGNS=np.array([[(-1)**((i & ((8>>u)|(8>>v))).bit_count()) for i in range(16)] for u,v in EDGES])
PI4=np.pi/4
def rz(x):return np.diag(np.exp(1j*x*np.array([1,-1])))
def norm(A):return float(np.linalg.norm(A,2))
def replay(K,theta,phase):
    W=kron(*K[0])
    for layer,row in zip(theta,K[1:]):
        W=kron(*row)@(np.exp(1j*layer@SIGNS)[:,None]*W)
    return phase*W
class Schedule:
    def __init__(self):
        self.phase=1.+0j
        self.K=[np.stack([I]*4)]
        self.theta=[]
    def loc(self,wire,op):
        self.K[-1][wire]=op@self.K[-1][wire]
    def add(self,edges):
        row=np.zeros(6)
        for pair,angle in edges.items():
            row[EDGES.index(tuple(sorted(pair)))]=angle
        self.theta.append(row)
        self.K.append(np.stack([I]*4))
    def leaf(self,path,A):
        rec=json.loads(path.read_text())
        blob=bytes.fromhex(rec['packet'])
        cert=codec63.verify(blob,rec['target'],Fraction(1,1<<P),Fraction(1,1<<(P+37)))
        assert Fraction(cert['bound'])*(1<<P)<Fraction(294,1000)
        cols,d=codec63.reconstruct(codec63.decode(blob))
        codec63._su8(cols,d)
        M=np.array([[x/d+1j*(y/d)for x,y in row]for row in zip(*cols)])
        ph=complex(*rec['phase'])
        assert norm(ph*M-A)<1e-12
        self.phase*=ph
        p,sg,t=codec63.read_frame(blob)
        assert p==P
        for j in range(9):
            edges={}
            ops=[]
            for level,mask,_,nums,den,_ in codec63.factors(p,sg,t):
                if level!=j:continue
                wire=[q for q in (1,2,3) if (8>>q)&mask]
                if not nums:
                    assert j==6 and mask==6
                    edges[tuple(wire)]=PI4
                    ops.append((1,rz(-PI4)))
                elif len(nums)==2:
                    edges[tuple(wire)]=np.arctan2(nums[1]/den,nums[0]/den)
                else:
                    w,x,y,z=(a/den for a in nums)
                    ops.append((wire[0],w*I+1j*(x*X+y*Y+z*Z)))
            if j:self.add(edges)
            for q,R in ops:self.loc(q,R)
    def flips(self,t,controls):
        self.loc(t,H)
        self.add({(q,t):PI4 for q in controls})
        self.loc(t,rz(-len(controls)*PI4))
        for q in controls:self.loc(q,rz(-PI4))
        self.phase*=np.exp(1j*len(controls)*PI4)
        self.loc(t,H)
    def mux(self,angles,side,gray=False):
        n=len(angles)
        t={4:1,8:0}[n]
        route=([(g^(g>>1),[]) for g in range(n)] if gray else
               [(0,[1,2]),(4,[]),(7,[5,6]),(3,[])] if n==8 else [(0,[1,2]),(3,[])])
        beta=np.array([[(-1)**((a & b).bit_count()) for a in range(n)] for b in range(n)]) @ angles/n
        ops=[]
        for j,(a,partners) in enumerate(route):
            ops.append((self.loc,(t,rz(beta[a]))))
            if partners:
                ops.append((self.add,({(t,4-(a^b).bit_length()):beta[b] for b in partners},)))
            if (j+1)<len(route) or side=='closed':
                flips=a^route[(j+1)%len(route)][0]
                ops.append((self.flips,(t,[3-i for i in range(3) if flips&(1<<i)])))
        # X_c D on right, D X_c on left. Each primitive is symmetric.
        for f,args in (reversed(ops) if side=='left' else ops):f(*args)
    def export(self):
        K=np.stack(self.K)
        phase=self.phase
        for row in K:
            for U in row:
                v=np.exp(.5j*np.angle(np.linalg.det(U)))
                phase*=v
                U/=v
        return dict(K=K,theta=np.array(self.theta),phase=phase)
def czzd(i,U,gray):
    blocks,angles=plan(U,not gray)
    s=Schedule()
    for j,A in enumerate(blocks):
        k=j+3 if gray and j in (1,2) else j
        s.leaf(HERE/'leaves'/f'{i}_{k}.json',A)
        if j==3:break
        if j==1:s.loc(0,H)
        s.mux(angles[j],'closed' if gray else ('right','closed','left')[j],gray)
        if j==1:s.loc(0,H)
    return s.export()
def serial(U):
    s=Schedule()
    qc=qs_decomposition(U)
    s.phase=np.exp(1j*float(qc.global_phase))
    for g in qc.data:
        ix=[3-qc.find_bit(w).index for w in g.qubits]
        if len(ix)==1:
            s.loc(ix[0],g.operation.to_matrix())
        else:
            assert g.operation.name=='cx'
            s.flips(ix[1],[ix[0]])
    packet=s.export()
    assert norm(replay(**packet)-Operator(qc).data)<1e-12
    return packet
def save(i,U,scheme,pkt):
    W=replay(**pkt)
    t=pkt['theta']
    assert np.max([len({k for z,pair in zip(row,EDGES) if z!=0 for k in pair}) for row in t])<=3
    L=len(t)
    if i<12:assert L==int(scheme[-2:])
    row=dict(id=i,scheme=scheme,layers=L,op_error=norm(W-U),unitarity_error=norm(W.conj().T@W-np.eye(16)),
             target_unitarity=norm(U.conj().T@U-np.eye(16)),target_det=abs(np.linalg.det(U)-1))
    print(i,scheme,L,row['op_error'],flush=True)
    assert row['op_error']<1e-10 and row['unitarity_error']<1e-11
    out=HERE/'circuits'/f'{i}_{scheme}.npz'
    with out.with_suffix('.writing').open('wb') as f:
        np.savez_compressed(f,target=U,**pkt)
    out.with_suffix('.writing').replace(out)
    return row
def main():
    (HERE/'circuits').mkdir(exist_ok=True)
    rows=[]
    for i in range(13):
        U=target(i)
        rows.append(save(i,U,'zxz95',serial(U)))
        for scheme,gray in [('czzd48',False),('gray56',True)]:
            rows.append(save(i,U,scheme,czzd(i,U,gray)))
    with (HERE/'replay.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
if __name__=='__main__':main()
