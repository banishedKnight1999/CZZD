"""Pulse extraction adapted from experiments_R3/compiler/verify.py."""
import sys,math
from exact_heis import *
import codec63
I8=np.eye(8,dtype=complex)
def ops(frame):
    # Independent unpacking in the computational basis. The fixed gate C
    # includes the extra -Z0 quarter-turn for the rational phase convention.
    angles=np.zeros((8,3))
    local=np.tile(I8,(9,1,1))
    spins=np.array([[1-2*int(bool(j&m)) for j in range(8)] for m in (4,2,1)])
    zz=np.array([spins[x]*spins[y]for x,y in [(0,1),(0,2),(1,2)]])
    for j,m,_,v,d,_ in codec63.factors(*codec63.read_frame(frame)):
        if not v:
            assert (j,m)==(6,6)
            angles[5,0]=np.pi/4
            local[j]=np.exp(-1j*np.pi/4*spins[0])[:,None]*local[j]
        elif len(v)==2:
            angles[j-1,(6,5,3).index(m)]=math.atan2(v[1],v[0])
        else:
            a,x,y,z=(u/d for u in v)
            K=np.array([[complex(a,z),complex(y,x)],[complex(-y,x),complex(a,-z)]])
            rows=np.arange(8)
            K8=K[((rows&m)!=0).astype(int)[:,None],((rows&m)!=0).astype(int)]
            K8*=((rows[:,None]^rows)&~m)==0
            local[j]=K8@local[j]
    w=local[0]
    for k,ang in enumerate(angles,1):w=local[k]@(np.exp(1j*(ang@zz))[:,None]*w)
    cols,d=codec63.reconstruct(codec63.decode(frame))
    mat=np.array([[complex(r/d,v/d) for r,v in col]for col in cols]).T
    assert np.linalg.norm(w-mat,2)<4e-14
    return local,angles,mat
