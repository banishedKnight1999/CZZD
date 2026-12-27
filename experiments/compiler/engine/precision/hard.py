from results import *
from selector import lift as physical
import negative
from refinehard import increasing

def run(p,bits=360):
    tag=504
    U=mp_target(tag,dps=100)
    t=now()
    r,u,V,sg=makeproxy(U,p)
    f=fm.frame(V);f.scale=Pow2(f.scale)
    data=json.loads(Path(f'work/{tag}_{p}.json').read_text())
    psi=[int(z,16) for z in data['psi']]
    limit=max(abs(z).bit_length()for z in psi)
    print('PROJ',p,limit,flush=True)
    assert limit>350
    t1=now()
    prev=[];unknown=[]
    for k,(zpair,dsign) in enumerate(increasing(psi,bits),1):
        print('root',k,float(zpair[0]),now()-t1,flush=True)
        if k>20:raise ArithmeticError("budget exceeded")
        out=physical.lift(f,*zpair,bits)
        if not out:
            neg=negative.lift(f,*zpair,bits)
            if neg:
                xn,yn,wn=neg
                assert negative.replay(f,wn)==(xn,yn)
                prev.append(wn)
                print('negative',k,flush=True)
            else:
                import poswide
                out=poswide.lift(f,*zpair,bits)
                if out is None:raise ArithmeticError('unresolved earlier branch')
            if out is None:continue
        print('positive',k,bits,now()-t1,flush=True)
        x,y,wit=out
        assert physical.replay(f,wit)==(x,y)
        t2=now()
        try:blob,rep=compile_box(u,F(1,1<<p),V,x,y,working_bits=(4700 if p==70 else max(2100,22*p+1200)))
        except Exception as e:print('word_error',k,str(e));raise
        report=c.verify(blob,r,F(1,1<<p),F(1,1<<(p+37)))
        W,d=c.reconstruct(c.decode(blob));c._su8(W,d)
        t3=now()
        w=mp.matrix([[mp.mpc(*W[j][i])/d for j in range(8)] for i in range(8)])
        op=mp.svd(w-U,compute_uv=False)[0]
        b=F(report['bound'])
        assert op<=mp.mpf(b.numerator)/b.denominator and b*2**p<F(294,1000)
        data.pop('psi')
        data.update(axes_s=t2-t1,recovery_s=t3-t2,wall_s=t3-t1+data['proxy_s']+data['projection_s'],op=float(op),b=float(b),
               ratio_e=float(op*(1<<p)),ratio_b=float(b*(1<<p)),projection_bits=limit,positive_polar=True,degree=294,
               axis_probes=k,axis_precision=bits,exact_su8=True,exact_box=False,success=True,first_positive=not unknown,adjugate=False,unresolved=unknown,
               bound_exact=report['bound'],root_derivative_sign=dsign,word=blob.hex(),degree_right=rep['right_degree'])
        Path(f'verified/{tag}_{p}.json').write_text(json.dumps(dict(summary=data,root_interval=[str(k) for k in zpair],negative_witnesses=prev,axis_witness=wit,output_report=report,grid=r)))
        print('GOOD',p,float(op),float(b))
        return
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
