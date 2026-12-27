from ordered import increasing
from strict294 import *
from targets import mp_target
from selector.worker63 import compile_box
import traceback
mp.dps=105
class Pow2(int):
    def __rfloordiv__(self,x):
        if type(x)is not int:return NotImplemented
        assert self==1<<(self.bit_length()-1)
        return x>>(self.bit_length()-1)
def isolate_ball(psi,pair):
    # Enclose true scaled coefficients using [-1,+2] around the midpoint polynomial.
    # Verify crossing and nonvanishing derivative independently using interval Horner.
    D,_=lift.arithmetic(64+max(v.denominator.bit_length() for v in pair))
    n=1<<(64+max(v.denominator.bit_length() for v in pair))
    lo,hi=pair
    a,b=math.floor(lo*n),math.ceil(hi*n)
    def horner(h,deriv):
        z=D(0,0)
        for j in range(294,deriv-1,-1):
            v=psi[j]
            z=z*h+D((v-1)*n,(v+2)*n)*(j if deriv else 1)
        return z
    L=horner(D(a,a),0);R=horner(D(b,b),0);J=horner(D(a,b),1)
    if (L.lo>0 and R.hi<0 or L.hi<0 and R.lo>0) and J.misses():
        return (F(a,n),F(b,n)),(1 if J.lo>0 else -1)

def goal(tag,p,data=None):
    U=mp_target(tag,dps=100)
    t=now()
    r,u,V,sg=makeproxy(U,p)
    f=fm.frame(V);f.scale=Pow2(f.scale)
    t1=now()
    if data is None:
        psi=[int(z,16)for z in Path(f'test{tag}_{p}.log').read_text().splitlines()]
    else:psi=[int(z,16)for z in data['psi']]
    limit=max(abs(z).bit_length()for z in psi)
    print('PROJ',tag,p,limit,flush=True)
    assert limit>350
    hard=tag>=500
    ps=(p+86 if not hard else p+155)
    errs=[]
    k=0
    for bits in ([max(450,ps+300),limit-310] if not hard else [min(limit-330,700+7*p),limit-260]):
        if bits<=ps:continue
        for pair in increasing(psi,bits):
            k+=1
            cert=isolate_ball(psi,pair)
            if cert is None:
                raise ArithmeticError("unverified real-root interval")
                continue
            zpair,dsign=cert
            try:ans=lift.evaluate(f,zpair,ps+40,bits+260 if not hard else max(1350,bits+750))
            except lift.Unresolved as e:
                raise ArithmeticError("unresolved lift "+str(e))
                continue
            if not ans['positive']:continue
            print('positive',k,bits,'time',now()-t1,flush=True)
            mid=lambda q:sum(q)/2
            y=(F(1),mid(ans['t']));x=f.axis((F(1),mid(ans['T'])),y)
            t2=now()
            try:
                blob,rep=compile_box(u,F(1,1<<ps),V,x,y,working_bits=max(1024,ps*4+500))
                print('word',rep,flush=True)
                cert63,info=box63.make(u,blob,p)
                print('box',info['radius_bits'],float(F(info['ratio'])),flush=True)
            except Exception as ex:
                print('failure word',repr(ex),flush=True);errs.append(str(ex))
                raise
                continue
            word=bytes.fromhex(cert63['word'])
            eps=F(1,1<<p)
            report=c.verify(word,r,eps,eps/(1<<37))
            assert F(report['bound'])<eps*F(294,1000)
            W,d=c.reconstruct(c.decode(word));c._su8(W,d)
            t3=now()
            w=mp.matrix([[mp.mpc(*W[j][i])/d for j in range(8)] for i in range(8)])
            diff=w-U
            op=mp.svd(diff,compute_uv=False)[0]
            b=F(report['bound'])
            assert op<=mp.mpf(b.numerator)/b.denominator
            print('GOOD',tag,p,float(op),float(b),now()-t,flush=True)
            if data:
                data.pop('psi')
                data.update(axes_s=t2-t1,recovery_s=t3-t2,wall_s=t3-t1+data['proxy_s']+data['projection_s'],op=float(op),b=float(b),
                       ratio_e=float(op*(1<<p)),ratio_b=float(b*(1<<p)),projection_bits=limit,positive_polar=True,degree=294,
                       axis_probes=k,axis_precision=bits,exact_su8=True,exact_box=True,success=True,
                       bound_exact=report['bound'],root_derivative_sign=dsign,word=word.hex(),degree_right=rep['right_degree'])
                Path(f'verified/{tag}_{p}.json').write_text(json.dumps(dict(summary=data,root_interval=[str(k) for k in zpair],cert=cert63,seed_report=rep,output_report=report,grid=r)))
            return
        print('errs',errs,now()-t,flush=True)
    raise ArithmeticError(errs[:8])
if __name__=='__main__':
    tag,p=map(int,sys.argv[1:3])
    data=json.loads(Path(f'work/{tag}_{p}.json').read_text()) if len(sys.argv)==3 else None
    goal(tag,p,data)
