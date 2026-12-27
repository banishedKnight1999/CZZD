"""Ordered, sign-certified recovery from the 294th-degree global projection."""
import csv,sys,json,os,contextlib,traceback
from pathlib import Path
BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/'precision'))
from hard import *
import negwide,poswide,widebox
from time import perf_counter
p=27
def adjcheck(f,wit,work):
    h=wit['working_bits']
    def stream():
        for M in (f.H,f.K):
            for b in range(2):
                for e in range(5):
                    for row in M:
                        for cell in row:
                            for k in cell[b][e]:yield format(k,'x')
        yield from (str(int(i)) for i in wit['reciprocal'])
        for t in wit['point']:
            yield format(int(t,16),'x')
            yield format(int(wit['radius'],16),'x')
            yield format(1<<h,'x')
    out=subprocess.run([str(here/'adj'),str(work)],input=' '.join(stream())+'\n',text=True,capture_output=True)
    if out.returncode:raise ArithmeticError(('adjugate',out.returncode,out.stderr[-512:]))
    t,r=map(int,out.stdout.split())
    assert t>=200
    return t,r

def ordered(f,psi,bits):
    prev=[];cells=[]
    for pair,dsign in increasing(psi,bits,cells):
        print('root',len(cells),float(pair[0]),flush=True)
        for func,sign in [(physical,1),(negative,-1),(poswide,1),(negwide,-1)]:
            out=func.lift(f,*pair,bits)
            if out:
                x,y,wit=out
                assert (physical if sign>0 else negative).replay(f,wit)==(x,y)
                break
        else:raise ArithmeticError(('unresolved earlier branch',len(cells)))
        if sign>0:
            return x,y,wit,pair,prev,cells[-1],dsign
        prev.append(wit)
    raise ArithmeticError('no positive root')

def nested(cert,pair,cell):
    ps,sg,fields=c.read_frame(bytes.fromhex(cert['seed']))
    g=F(fields[4],(1<<(ps+8))-1)
    rad=F(1,1<<cert['radius_bits'])
    assert -1<g-rad<g+rad<0
    t0,t1=sorted(-2*a/(1-a*a)for a in (g-rad,g+rad))
    z0,z1=t0-1/t0,t1-1/t1
    lo,hi=cell
    assert (lo is None or lo<z0) and (hi is None or hi>z1) and z0<pair[0]<pair[1]<z1

def makebox(u,blob,ps,pair,cell):
    word,gap=widebox.rounded(blob,p)
    Q=1<<(ps+40)
    J,e=widebox.data(u,blob,Q)
    with mp.workprec(ps+64):
        A=mp.matrix([[mp.mpf(v)/Q for v in row] for row in J])
        inv=A**(-1)
        C=[[int(mp.nint(inv[i,j]*(1<<48))) for j in range(63)] for i in range(63)]
    h=max(p+30,(ps+12)//2)
    cert=dict(format='QIS63-exact/1',p=p,seed=blob.hex(),word=word.hex(),C=C,radius_bits=h)
    res=widebox.certify(u,cert)
    nested(cert,pair,cell)
    return word,cert,res

def run(tag,bits=550,ps=274,work=2240,adjbits=5700):
    dest=Path(f'verified/{tag}_{p}.json')
    if dest.exists():return True
    start=now()
    rec=dict(stage='recover',tag=tag,p=p,axis_precision=bits,seed_bits=ps,recovery_bits=work,adj_precision=adjbits)
    try:
        phase='reload'
        U=mp_target(tag,dps=100)
        r,u,V,sg=makeproxy(U,p)
        f=fm.frame(V);f.scale=Pow2(f.scale)
        data=json.loads(Path(f'work/{tag}_{p}.json').read_text())
        psi=[int(z,16) for z in data.pop('psi')]
        limit=max(abs(z).bit_length()for z in psi)
        assert limit>350
        t0=now()
        rec['reload_s']=t0-start
        phase='ordered'
        x,y,wit,pair,prev,cell,dsign=ordered(f,psi,bits)
        t1=now()
        rec.update(axes_s=t1-t0,axis_probes=len(prev)+1,lift_bits=max(w['working_bits'] for w in prev+[wit]))
        print('accepted',rec,flush=True)
        phase='adjugate'
        at,ar=adjcheck(f,wit,adjbits)
        t2=now()
        rec.update(adj_s=t2-t1,adj_T_bits=at,adj_R_bits=ar)
        phase='seed'
        seed,rep=compile_box(u,F(1,1<<ps),V,x,y,working_bits=work)
        t3=now()
        rec['seed_s']=t3-t2
        phase='box'
        word,cert,inv=makebox(u,seed,ps,pair,cell)
        t4=now()
        rec.update(box_s=t4-t3,box_radius_bits=cert['radius_bits'],gain=float(F(inv['ratio'])))
        phase='integer'
        eps=F(1,1<<p)
        report=c.verify(word,r,eps,eps/(1<<37))
        W,d=c.reconstruct(c.decode(word));c._su8(W,d)
        b=F(report['bound'])
        assert b<eps*F(294,1000)
        t5=now()
        rec.update(integer_s=t5-t4,recovery_s=t5-t2,ok=True,elapsed_s=t5-start)
        phase='reference'
        w=mp.matrix([[mp.mpc(*W[j][i])/d for j in range(8)] for i in range(8)])
        op=mp.svd(w-U,compute_uv=False)[0]
        assert op<=mp.mpf(b.numerator)/b.denominator
        rec['reference_s']=now()-t5
        data.update(rec)
        data.update(op=float(op),b=float(b),ratio_e=float(op/float(eps)),ratio_b=float(b/eps),projection_bits=limit,positive_polar=True,degree=294,
                    exact_su8=True,exact_box=True,success=True,first_positive=True,adjugate=True,unresolved=[],
                    bound_exact=report['bound'],root_derivative_sign=dsign,word=word.hex(),degree_right=rep['right_degree'])
        logs=[json.loads(z) for z in Path(f'records/{tag}.jsonl').read_text().splitlines()]
        old=sum(z.get('elapsed_s',z.get('seconds_including_target',0)) for z in logs)
        data.update(wall_s=old+t5-start)
        dest.write_text(json.dumps(dict(summary=data,root_interval=list(map(str,pair)),negative_witnesses=prev,axis_witness=wit,cert=cert,seed_report=rep,output_report=report,grid=r)))
    except Exception as ex:
        traceback.print_exc()
        rec.update(ok=False,error=repr(ex),phase=phase,elapsed_s=now()-start)
    print('finish',rec,flush=True)
    with open(f'records/{tag}.jsonl','a') as f:f.write(json.dumps(rec)+'\n')
    return rec['ok']

if __name__=='__main__':
    for tag in map(int,sys.argv[1:]):
        while not Path(f'work/{tag}_{p}.json').exists():time.sleep(.8)
        if not run(tag):print('retry needed',tag)
