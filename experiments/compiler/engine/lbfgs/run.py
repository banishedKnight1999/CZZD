"""QIS63 R2 baseline. Uses SciPy 1.15.3 L-BFGS-B, driven via setulb to avoid wrapper overhead."""
import os,sys,ctypes,csv,json,time,math
from pathlib import Path
for name in ('BLIS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[name]='1'
import numpy as np
from scipy.optimize import _lbfgsb as lb
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
dll=ctypes.CDLL(str(here/'eval.so'))
cost=dll.cost
cost.restype=ctypes.c_double
cost.argtypes=[ctypes.c_void_p]*4
SEED=96472231
S3=[0,21,34,39]
S2=[*range(5,21,2),*range(24,34,2)]
def start(idx,r):
    rng=np.random.default_rng(np.random.SeedSequence([SEED,idx,r]))
    z=rng.uniform(-np.pi,np.pi,63)
    z[S3]=np.arcsin(np.sqrt(rng.random(4)))
    z[S2]=np.arccos(rng.uniform(-1,1,len(S2)))
    return z
def obj(z,t):
    m=np.empty_like(t);g=np.empty_like(z)
    f=cost(z.ctypes.data,t.ctypes.data,g.ctypes.data,m.ctypes.data)
    return f,g,m
def python_ref(z):
    i=np.eye(2);x=np.array([[0,1],[1,0]]);y=1j*np.array([[0,-1],[1,0]]);s=np.diag([1,-1])
    def q(k,n):
        a,b,c=z[k:k+3];u,v=np.cos(a), np.sin(a)
        if n==3:return u*(np.cos(b)*i+1j*np.sin(b)*s)+1j*v*(np.cos(c)*x+np.sin(c)*y)
        if n==2:return u*i+1j*v*(np.cos(b)*x+np.sin(b)*y)
        return u*i+1j*v*(s if k==3 else y)
    w=np.eye(8);h=42
    for j in range(9):
        if j>0:
            # Original (non-compensated) R2 physical circuit.
            a=0 if j==7 else (np.pi/4 if j==6 else z[h]); h+=j not in (6,7)
            b=0 if j==3 else z[h]; h+=j!=3
            c=z[h];h+=1
            zz=np.kron(s,s)
            w=np.exp(1j*np.diag(a*np.kron(zz,i)+b*np.kron(s,np.kron(i,s))+c*np.kron(i,zz)))[:,None]*w
        u=q(0,3) if not j else (i-1j*x-1j*y+1j*s)/2 if j in (3,5) else q(4,1)@q(3,1)@np.diag(np.exp([-1j*np.pi/4,1j*np.pi/4])) if j==8 else i
        l=q(5+2*j,3 if j==8 else 2)
        r=q([24,26,28,30,32,34,37,38,39][j],2 if j<5 else 3 if j in (5,8) else 1)
        w=np.kron(u,np.kron(l,r))@w
    assert h==63
    return w
def solve(z,t,cap,m=15):
    begin=time.perf_counter()
    t=np.ascontiguousarray(t,dtype=complex)
    x=np.array(z,copy=True,dtype=float)
    g=np.zeros(63);mat=np.empty_like(t)
    ptr=(x.ctypes.data,t.ctypes.data,g.ctypes.data,mat.ctypes.data)
    n=63
    lo=np.zeros(n);hi=np.zeros(n);nbd=np.zeros(n,np.int32)
    wa=np.zeros(2*m*n+5*n+11*m*m+8*m); iw=np.zeros(3*n,np.int32)
    state=np.zeros(2,np.int32);ls=np.zeros(4,np.int32);ii=np.zeros(44,np.int32)
    ds=np.zeros(29);lt=np.zeros(2,np.int32)
    args=(g,0.,1e-13,wa,iw,state,ls,ii,ds,30,lt)
    # ftol=0, gtol=1e-13. Periodic angles have no artificial bounds.
    count=nev=0; f=0.; trace={};marks=(100,500,1000,2000,4000,8000)
    while True:
        lb.setulb(m,x,lo,hi,nbd,f,*args)
        flag=int(state[0])
        if flag==3:
            f=cost(*ptr);nev+=1
        elif flag==1:
            count+=1
            if count in marks:trace[count]=math.sqrt(2*f)
            if count>=cap:
                state[:]=[5,504];break
        else:break
    f=cost(*ptr)
    wall=time.perf_counter()-begin
    op=float(np.linalg.norm(mat-t,2));fro=math.sqrt(2*f)
    assert abs(fro-np.linalg.norm(mat-t))<1e-12
    assert np.max(abs(python_ref(x)-mat))<2e-14
    result=dict(iter=count,nfev=nev,status=int(state[0]),info=int(state[1]),seconds=wall,op=op,fro=fro,grad_inf=float(np.max(abs(g))))
    result.update({f'fro{l}':trace.get(l,fro)for l in marks if l<=cap})
    return result,x
def check():
    er=[];der=[]
    for idx in range(5):
        x=start(0,idx);t=np.ascontiguousarray(python_ref(start(10,idx)))
        f,g,w=obj(x,t)
        er.append(np.max(abs(w-python_ref(x))).item())
        for j in range(63):
            h=1e-5;d=np.eye(63)[j]*h
            e=(obj(x+d,t)[0]-obj(x-d,t)[0])/(2*h)-g[j]
            der.append(abs(e).item())
    assert max(er)<1e-14 and max(der)<1e-8
    print(dict(max_matrix_error=max(er),max_analytic_gradient_error=max(der)))
if __name__=='__main__':
    check()
    from targets import target
    if sys.argv[1]=='pilot':
        for i in [119,632]:
            w=target(i)
            for r in range(7):
                print(i,r,solve(start(i,r),w,4000)[0],flush=True)
        sys.exit()
    att,fam,count,offset,cap=sys.argv[1:]
    n0={'haar':0,'hard':504}[fam]
    path=here/f'{fam}_{offset}.csv'
    angles=[]
    with path.open('w',newline='')as fp:
        writer=None
        for i in range(n0,n0+int(count)):
            w=target(i)
            for r in range(int(offset),int(offset)+int(att)):
                result,theta=solve(start(i,r),w,int(cap))
                rec=dict(family=fam,id=i,restart=r+1,**result)
                if not writer:writer=csv.DictWriter(fp,fieldnames=list(rec));writer.writeheader()
                writer.writerow(rec)
                angles.append(theta)
            fp.flush()
            print(fam,i,time.strftime('%H:%M:%S'),flush=True)
    np.save(here/f'{fam}_{offset}.npy',np.array(angles))
