"""Check the simulation input against the physical target and integer packet."""
from exact_heis import *
from extract import ops,codec63
import json
if not __debug__:raise RuntimeError('Enable Python assertions')
X,Y,Z=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],np.diag([1,-1])])
I=np.eye(2)
h=sum(np.kron(x,x) for x in (X,Y,Z))
A=np.kron(h,I)
B=np.kron(I,h)
assert np.array_equal(A+B,Hmat())
def evo(h):
    e,V=np.linalg.eigh(h)
    return (V*np.exp(-1j*e/5))@V.conj().T
U=complex128()
assert np.linalg.norm(U-evo(A+B),2)<1.e-14
print('distance to first-order product',np.linalg.norm(U-evo(B)@evo(A),2))
report=json.loads((here/'packet.json').read_text())
R=report['target']
assert gridcheck(R)==report['grid_error_bound']
frame=bytes.fromhex(report['frame'])
eta=F(1,2**27)
rep=codec63.verify(frame,R,eta,eta/(1<<37))
assert rep==report['verified'] and rep['passed'] and F(rep['bound'])<F(294,1000)*eta
cols,d=codec63.reconstruct(codec63.decode(frame))
codec63._su8(cols,d)
with mp.workdps(150):
    w=mp.matrix([[mp.mpc(*cols[j][i])/d for j in range(8)] for i in range(8)])
    op=mp.svd(w-target(),compute_uv=False)[0]
    assert abs(op-mp.mpf(report['operator_error'])) < mp.mpf('1e-39')
L,theta,W=ops(frame)
with np.load(here/'inputs'/'qis'/'600.npz') as z:
    assert np.max(abs(L-z['local']))<1e-14 and np.max(abs(theta-z['theta']))<1e-14
    assert complex(z['phase'].item())==1
print('verified error bound',float(F(rep['bound'])))
print('measured operator error',float(op))
