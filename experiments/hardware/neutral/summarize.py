"""Compare independent channels, and compute target-matched statistics."""
import os
for key in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[key]='1'
import numpy as np,csv,json
from pathlib import Path
D=Path(__file__).resolve().parent
def read(name):
    with (D/name).open() as f:return list(csv.DictReader(f))
def write(name,rows):
    with (D/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0])
        w.writeheader()
        w.writerows(rows)
def col(data,k):return np.array([float(a[k]) for a in data])
def sel(data,scheme,n=100):return sorted([r for r in data if r['scheme']==scheme and int(r['id'])<n],key=lambda r:int(r['id']))
def idx(r):return int(r['id']),r['scheme']
def gain(a,b):return 1-(1-a)/(1-b)
def span(x):return np.percentile(x,[2.5,97.5])
def med(x,ix):return np.median(x),np.median(x[ix],axis=1)
def comparison(x,y,ix):
    f,a=med(x,ix)
    g,b=med(y,ix)
    lo,hi=span(gain(a,b))
    return dict(avg_czzd=f,avg_base=g,gain=gain(f,g),lo95=lo,hi95=hi,delta=f-g,wins=int(np.sum(x>y)),n=len(x))
def main():
    three=read('three/main.csv')
    alt={idx(r):r for r in read('extras.csv')}
    R={idx(r):r for r in read('replay3.csv')}
    grid=read('three/grid.csv')
    assert len(R)==len(alt)==len(three)==315 and len(grid)==7245
    phi=np.load(D/'three/witnesses.npy',allow_pickle=False)
    assert phi.shape==(315,8)
    audit={}
    def verify(k,x,y,tol=1e-11):
        v=abs(float(x)-float(y))
        assert v<tol,(k,x,y,v)
        audit[k]=max(audit.get(k,0.),v)
    combined=[]
    for r,v in zip(three,phi):
        i,name=idx(r)
        ref=R[i,name]
        q=alt[i,name]
        for key in ['avg','segments','switches','exposure','echo','avg_relax','avg_dephase','avg_k0','avg_k2','avg_shuttle']:
            verify('3_'+key,ref[key],r[key])
        verify('3_extra_avg',q['avg'],r['avg'])
        verify('3_process',r['avg'],(1+8*float(r['process']))/9)
        assert float(r['lo'])<=float(r['hi'])<=float(r['avg'])+1e-12
        M=np.load(D/'maps'/f'{i}_{name}.npy')
        h=np.outer(v,v.conj()).ravel()
        z=(h@M)@h.conj()
        assert abs(z.imag)<1e-12
        verify('3_witness',z.real,r['hi'])
        verify('3_trace',(M.trace().real+8)/72,r['avg'])
        combined.append({**r,**{k:v for k,v in ref.items() if k in ('avg_reversed','avg_move5','avg_move10')},
                         **{k:v for k,v in q.items() if k not in ('avg','exposure')}})
    write('three_combined.csv',combined)
    print('Max absolute differences',audit)
    (D/'crosscheck.json').write_text(json.dumps(audit,indent=2))
    curves=[];paired=[];stats=[];effects=[];sensitivity=[]
    ix=np.random.default_rng(716785).integers(100,size=(10000,100))
    for p in sorted(set(col(grid,'p2'))):
        subset=[r for r in grid if float(r['p2'])==p]
        X={}
        for scheme in ['qis','zxz','qsd']:
            rows=sel(subset,scheme)
            assert list(col(rows,'id'))==list(range(100))
            x=X[scheme]=col(rows,'avg')
            m,boot=med(x,ix)
            lo,hi=span(boot)
            curves.append(dict(p2=p,scheme=scheme,avg=m,lo95=lo,hi95=hi,mean_avg=np.mean(x),n=100))
        if p>0:
            for name in ['zxz','qsd']:
                paired.append(dict(p2=p,baseline=name,**comparison(X['qis'],X[name],ix)))
    write('curves.csv',curves)
    write('paired.csv',paired)
    for label in ['Haar','Toffoli','Fredkin','QFT3','Trotter','FullHeisenberg']:
        for name in ['qis','zxz','qsd']:
            rows=[r for r in combined if r['target']==label and r['scheme']==name]
            assert len(rows)==(100 if label=='Haar' else 1),(label,name)
            stats.append(dict(target=label,scheme=name,n=len(rows),**{k:np.median(col(rows,k)) for k in
                ['layers','avg','process','lo','hi','echo','exposure','segments','avg_shuttle','single','xpulses','switches','avg_local','avg_local_move','zone_avg','zone_local']}))
    write('three_summary.csv',stats)
    for key in ['avg','avg_relax','avg_dephase','avg_k0','avg_k2','avg_shuttle','avg_move5','avg_move10','avg_reversed','avg_local','avg_local_move','zone_avg','zone_local']:
        x=col(sel(combined,'qis'),key)
        for sch in ('zxz','qsd'):
            y=col(sel(combined,sch),key)
            sensitivity.append(dict(model=key,baseline=sch,**comparison(x,y,ix)))
    write('sensitivity.csv',sensitivity)
    for name in ('qis','zxz','qsd'):
        rows=sel(combined,name)
        kv={}
        for key in ('avg','avg_off','avg_relax','avg_dephase','avg_local','avg_local_move'):
            x=1-col(rows,key)
            if key=='avg_off':
                assert max(abs(x))<1e-12
                x*=0
            m,boot=med(x,ix)
            kv[key]=np.r_[m,boot]
        # Split physical loss symmetrically. Grey then hatched increments are conditional.
        h=kv['avg']
        r=.5*(kv['avg_relax']-kv['avg_off']+h-kv['avg_dephase'])
        z=h-r
        g=kv['avg_local']-h
        sh=kv['avg_local_move']-kv['avg_local']
        record=dict(scheme=name)
        for part,v in [('phase',z),('decay',r),('local',g),('shuttle',sh),('base',h),('with_local',h+g),('with_move',h+g+sh)]:
            assert min(v)>-1.e-11
            record[part]=v[0]
            record[part+'_lo95'],record[part+'_hi95']=span(v[1:])
        effects.append(record)
    write('breakdown.csv',effects)
    print('Paired gain at 0.5%',[(r['model'],round(r['gain']*100,4)) for r in sensitivity if r['baseline']=='zxz'])
    print('Range',np.array([min(x['gain'] for x in paired if x['baseline']=='zxz'),max(x['gain'] for x in paired if x['baseline']=='zxz')])*100)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    main()
