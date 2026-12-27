"""Segment-resolved neutral-atom channels for the three-qubit benchmark."""
from pathlib import Path
import sys, os, json, csv, argparse, time
from concurrent.futures import ProcessPoolExecutor
HERE=Path(__file__).resolve().parent
SRC=HERE.parents[1]/'three'
sys.path[:0]=[str(SRC),str(SRC/'full_heis')]
from run_ions import (ideal,check_local,opnorm,fold,circuit,WORDS,BASIS,BD,IMG,A,WIRES,EDGES,
                      ECHO,SHIFT,IDS,SCHEMES,P2,REF,targets,ppt,witness)
from exact_heis import complex128
import numpy as np
if not __debug__:raise RuntimeError('Enable assertions')
I8=np.eye(8,dtype=complex)
I64=np.eye(64)
EPS=1.e-13
FULL=600
SWITCH=1.e-4
def calibration(p,k):
    # Solve using dimensionless rates Gamma*t0 over t0 = a/J.
    if p==0:return 0.,0.
    left,right=0.,1.
    for _ in range(64):
        g=(left+right)/2
        if 2*np.exp(-(.5+k)*g)+np.exp(-g)>np.sqrt(16-20*p)-1:left=g
        else:right=g
    g=(left+right)/2
    return g,k*g
def p_calibrated(g,h):
    return 1-(4+(1+2*np.exp(-g/2-h)+np.exp(-g))**2)/20
G0,H0=calibration(.005,.5)
CONFIG=[calibration(p,.5) for p in P2]+[calibration(.005,0),calibration(.005,2),(0.,0.),(G0,0.),(0.,H0),(G0,H0)]
G,H=np.array(CONFIG).T
B=len(G)
K0,K2,OFF,RELAX,DEPHASE,SHUTTLE=range(len(P2),B)
assert P2[REF]==.005 and P2[0]==0
calerr=float(np.max(abs(p_calibrated(G[:K2+1],H[:K2+1])-np.r_[P2,.005,.005])))
assert calerr<1e-14
XMAT=[WIRES[k,1] for k in range(3)]+[I8]
XY=[np.where((WORDS[:,k]==1)|(WORDS[:,k]==2))[0] for k in range(3)]
ZROW=[np.where(WORDS[:,k]==3)[0] for k in range(3)]
IROW=[np.where(WORDS[:,k]==0)[0] for k in range(3)]
XPTM=np.array([np.where(WORDS[:,k]>=2,-1.,1.) for k in range(3)]+[np.ones(64)])
def schedule(t):
    """Input in radians. Output intervals in units of pi/(4J)."""
    q=t/A
    nz=np.flatnonzero(t!=0)
    if not len(nz):return (),[],np.zeros(3,dtype=int)
    if len(nz)==1:
        j=nz[0]
        active=EDGES[j]
        flip=active[0] if q[j]<0 else -1
        return active,[(flip,abs(q[j]))],np.zeros(3,dtype=int)
    dots=(q+2*SHIFT)@ECHO.T
    total=-np.min(dots,axis=1)
    i=np.flatnonzero(total<=total.min()+EPS)[0]
    times=(dots[i]+total[i])/4
    assert min(times)>-EPS and np.max(abs(times@ECHO-q-2*SHIFT[i]))<EPS
    return (0,1,2),[(k-1,d) for k,d in enumerate(times) if d>EPS],SHIFT[i]
def decay(S,dt,active):
    d=np.exp(-G*dt)[:,None,None]
    c=np.exp(-(.5*G+H)*dt)[:,None,None]
    for k in active:
        S[:,XY[k]]*=c
        S[:,ZROW[k]]=d*S[:,ZROW[k]]+(1-d)*S[:,IROW[k]]
def pure_bounds(T,i):
    info,v=witness.pure(T,n=12,seed=61393+5*i,its=180)
    hi=float(info['witness'])
    # The PPT formula with Y=0, then with optimized Hermitian Y.  No
    # unitality assumption or identity-path lower bound enters here.
    HH=(T+T.conj().T)/2
    lo=float(np.linalg.eigvalsh(ppt.primal(HH))[0])
    n=0
    for count,tol in [(256,1.e-6),(1024,1.e-4)]:
        if hi-lo<tol:break
        u,Y=ppt.solve(T,hi,it=count)
        ppt.check(T,Y,v)
        if u>lo:lo,n=u,count
    assert lo<=hi+1.e-10 and abs(np.linalg.norm(v)-1)<1e-10
    return min(lo,hi),hi,v,n
def run_one(i,U,label,scheme):
    src=SRC if i!=FULL else SRC/'full_heis'
    with np.load(src/'inputs'/scheme/f'{i}.npz') as f:
        th,K,phi=f['theta'],f['local'],complex(f['phase'].item())
    check_local(K)
    W=circuit(th,K,phi)
    err=opnorm(W-U)
    assert err<(.294*2**-27 if scheme=='qis' else 1.e-10)
    t,L=fold(th,K)
    S=np.broadcast_to(ideal(L[0]),(B,64,64)).copy()
    W2=L[0]
    duration=exposure=0.
    switches=0
    allsegs=[]
    previous=None
    for j,row in enumerate(t):
        active,seq,shift=schedule(row)
        if scheme!='qis':
            assert len(active)==2 and len(seq)==1 and abs(seq[0][1]-1.)<EPS
            if previous is not None and previous!=active:
                moves=set(previous)^set(active)
                assert len(moves)==2
                switches+=1
                for k in sorted(moves):S[SHUTTLE,XY[k]]*=1-2*SWITCH
            previous=active
        # Edge shifts of +pi/2 leave local Pauli products to invert after the layer.
        extra=(-1j)**((IMG@shift).astype(int)%4)
        after=L[j+1]*extra[None,:]
        if seq:
            edges=[u in active and v in active for u,v in EDGES]
            generator=IMG@np.asarray(edges,float)
        for h,(flip,dt) in enumerate(seq):
            duration+=dt
            exposure+=len(active)*dt
            allsegs.append(dict(id=i,scheme=scheme,layer=j,segment=h,active='-'.join(map(str,active)),
                               flip=flip,dt=dt,s01=shift[0],s02=shift[1],s12=shift[2]))
            # First ideal X, then all positive ZZ, then lab-frame damping,
            # then the restoring X.  flip=-1 indexes the identity.
            V=np.exp(1j*A*dt*generator)[:,None]*XMAT[flip]
            S=ideal(V)@S
            decay(S,dt,active)
            if flip!=-1:S*=XPTM[flip][None,:,None]
            W2=XMAT[flip]@V@W2
        W2=after@W2
        S=ideal(after)@S
    W2*=phi
    schedule_err=opnorm(W2-W)
    assert schedule_err<2e-12
    S=ideal(U.conj().T)@S
    tp_err=float(np.max(abs(S[:,0]-I64[0])))
    zero_err=float(np.max(abs(S[0]-ideal(U.conj().T@W))))
    assert max(tp_err,zero_err)<1e-10
    assert np.max(abs(S[OFF]-S[0]))<1e-12
    assert np.max(abs(S[DEPHASE,:,0]-I64[:,0]))<1e-10
    proc=S.trace(axis1=1,axis2=2)/64
    avg=(8*proc+1)/9
    assert abs(avg[0]-1)<1e-10 and np.all(np.diff(avg[:len(P2)])<0)
    assert avg[REF]<min(avg[RELAX],avg[DEPHASE]) and avg[SHUTTLE]<=avg[REF]+1e-11
    if scheme=='qis':assert switches==0 and abs(avg[SHUTTLE]-avg[REF])<1e-12
    T=BASIS@S[REF]@BD
    J=T.reshape(8,8,8,8).transpose(0,2,1,3).reshape(64,64)
    assert np.max(abs(J-J.conj().T))<1e-10
    assert np.max(abs(J.reshape(8,8,8,8).trace(axis1=0,axis2=2)-I8))<1e-10
    choi=float(np.linalg.eigvalsh(J)[0])
    assert choi>=-1.e-10
    lo,hi,v,n=pure_bounds(T,i)
    assert hi<=avg[REF]+1.e-10
    grid=[dict(id=i,target=label,scheme=scheme,p2=p,avg=avg[j],process=proc[j]) for j,p in enumerate(P2)]
    main=dict(**grid[REF],lo=lo,hi=hi,gap=hi-lo,layers=len(th),echo=duration,exposure=exposure,
              segments=len(allsegs),switches=switches,avg_k0=avg[K0],avg_k2=avg[K2],avg_off=avg[OFF],
              avg_relax=avg[RELAX],avg_dephase=avg[DEPHASE],avg_shuttle=avg[SHUTTLE],
              ideal_op_err=err,schedule_err=schedule_err,zero_ptm_err=zero_err,tp_err=tp_err,choi_min=choi,
              nonunital=float(np.linalg.norm(S[REF,1:,0])),ppt_iters=n)
    return main,grid,v,allsegs
def run_group(i):
    U=complex128() if i==FULL else targets.target(i)
    label='FullHeisenberg' if i==FULL else ('Trotter' if i==503 else targets.name(i))
    return [run_one(i,U,label,scheme) for scheme in SCHEMES]
def write(filename,rows):
    with (HERE/filename).open('w',newline='') as f:
        out=csv.DictWriter(f,list(rows[0]))
        out.writeheader()
        out.writerows(rows)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,choices=(1,2),default=2)
    ap.add_argument('--smoke',action='store_true')
    args=ap.parse_args()
    start=time.monotonic()
    ids=(0,500,501,502,503,FULL) if args.smoke else (*IDS,FULL)
    m,g,v,s=[],[],[],[]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for j,rows in enumerate(pool.map(run_group,ids),1):
            for r,grid,x,segments in rows:
                m.append(r);g.extend(grid);v.append(x);s.extend(segments)
                if args.smoke:print(r['id'],r['scheme'],r['avg'],r['lo'],r['gap'],r['echo'],r['switches'])
            if j%10==0 or j in (1,len(ids)):print(j,round(time.monotonic()-start,3),flush=True)
    if args.smoke:
        assert len(m) == 18
        assert {(r['id'], r['scheme']) for r in m} == {(i, s) for i in ids for s in SCHEMES}
        assert all(0 < r['avg'] <= 1 for r in m)
        return
    assert len(m)==315 and len(g)==315*len(P2)
    expected={}
    for root in (SRC,SRC/'full_heis'):
        with (root/'main.csv').open() as f:
            for row in csv.DictReader(f):expected[int(row['id']),row['scheme']]=float(row['echo'])
    delta=max(abs(r['echo']-expected[r['id'],r['scheme']]) for r in m)
    assert delta<1e-11
    write('main.csv',m);write('grid.csv',g);write('segments.csv',s)
    np.save(HERE/'witnesses.npy',np.array(v))
    meta=dict(n_circuits=len(m),n_grid=len(g),n_segments=len(s),p2=P2.tolist(),p2_main=P2[REF],kappa=.5,
              gamma1_t0=G0,gammaphi_t0=H0,shuttle_phase_flip=SWITCH,max_echo_delta=delta,calibration_err=calerr,
              max_values={k:max(row[k] for row in m) for k in ('gap','tp_err','zero_ptm_err','schedule_err','ideal_op_err','nonunital')},
              min_choi=min(r['choi_min'] for r in m),python=sys.version,numpy=np.__version__)
    (HERE/'checks.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(meta)
if __name__=='__main__':main()
