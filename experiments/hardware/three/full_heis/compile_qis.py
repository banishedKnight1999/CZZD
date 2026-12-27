import sys, json, math
from exact_heis import *
fast = here.parents[2]/'compiler'/'engine'/'fast'
if not fast.is_dir():
    raise FileNotFoundError('Use the source folder next to experiments/compiler to resynthesize target 600.')
sys.path.insert(0,str(fast))
import accelerated, pipeline, codec63
if not __debug__:raise ValueError('Enable Python assertions')
p=27
eta=F(1,2**p)
U=target()
R=pipeline.make_target(U,p)
grid_error=gridcheck(R)
print('grid error bound',grid_error,flush=True)
blob,report=accelerated.recover(R,p,plans=[(225,680),(480,1280),(720,1800),(1100,2500)],verbose=True)
rep=codec63.verify(blob,R,eta,eta/(1<<37))
assert rep['passed'] and F(rep['bound'])<F(294,1000)*eta
cols,d=codec63.reconstruct(codec63.decode(blob))
codec63._su8(cols,d)
with mp.workdps(150):
    w=mp.matrix([[mp.mpc(*cols[j][i])/d for j in range(8)] for i in range(8)])
    op=mp.svd(w-U,compute_uv=False)[0]
    assert op<mp.mpf(F(rep['bound']).numerator)/F(rep['bound']).denominator
print('success',float(op),rep,flush=True)
(here/'packet.json').write_text(json.dumps(dict(target=R,p=p,frame=blob.hex(),report=report,verified=rep,
                  grid_error_bound=grid_error,operator_error=mp.nstr(op,30)),indent=2,default=str)+'\n')
