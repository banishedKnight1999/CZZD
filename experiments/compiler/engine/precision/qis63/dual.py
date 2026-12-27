"""Equal-length profiles. Byte 1 selects the global eight-layer construction. Byte 6 selects free six."""
import codec63,codec6,sys
from pathlib import Path
from fractions import Fraction as F
def codec(b):
    if b[:6]==b'QIS63\x06':return codec6
    if b[:6]==b'QIS63\x01':return codec63
    raise ValueError('unknown QIS63 profile')

def six(T,p,r=0,tries=16,seed=43001):
    import numpy as np
    from polish import improve
    sys.path.append(str(Path(__file__).resolve().parent.parent/'zzbench'))
    import certify,bench
    h=bench.lib()
    U,d=codec63._target(T)
    arr=np.ascontiguousarray(np.array([[x/d+1j*(z/d) for x,z in col]for col in U]).T)
    for index in range(tries):
        info=np.empty(6);y=bench.initial(seed,index);tr=np.empty(201);J=np.empty((63,64))
        h.solve(0,bench.addr(arr),bench.addr(y),200,bench.addr(tr),bench.addr(info),bench.addr(J))
        if info[0]>1e-7:continue
        try:
            sg,*t=certify.encode(y,0)
            b=codec6.pack(27,sg,t)
            if p!=27:b=improve(T,b,p,max(2,(p+31)//22))
            a=codec6.verify(b,T,F(1,1<<p),r)
            return b,dict(a,route='free6',trials=index+1)
        except (ArithmeticError,ValueError,np.linalg.LinAlgError):continue
    raise ArithmeticError('no verified short frame within budget')

