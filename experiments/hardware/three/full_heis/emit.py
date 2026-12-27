import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[key]='1'
import sys,json,math
from exact_heis import *
import serial
from serial import qiskit,scipy

def store(scheme,**data):
    path=here/'inputs'/scheme
    path.mkdir(parents=True,exist_ok=True)
    np.savez_compressed(path/'600.npz',**data)
if not __debug__:raise RuntimeError('Enable Python assertions')
V=complex128()
summary=dict(qiskit=qiskit.__version__,numpy=np.__version__,scipy=scipy.__version__,mpmath=mp.__version__)
for scheme in ['zxz','qsd']:
    packet,stats=serial.solve(V,scheme)
    print(stats)
    summary[scheme]=stats
    store(scheme,**packet)
(here/'serial.json').write_text(json.dumps(summary,indent=2)+'\n')
from extract import ops,codec63
data=json.loads((here/'packet.json').read_text())
R=data['target']
assert gridcheck(R)==data['grid_error_bound']
frame=bytes.fromhex(data['frame'])
rep=codec63.verify(frame,R,F(1,2**27),F(1,2**64))
assert rep['passed'] and F(rep['bound'])<F(294,1000*2**27)
codec63._su8(*codec63.reconstruct(codec63.decode(frame)))
L,theta,W=ops(frame)
err=np.linalg.norm(V-W,2)
assert err<float(F(rep['bound']))+1.e-15
print('certified frame',err)
store('qis',local=L,theta=theta,phase=1+0j)
