import sys,math,subprocess,itertools
from pathlib import Path
HOME4=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME4.parent/'precision'))
from strict294 import *
def grid2():
    # Fixed dyadic approximants of equally spaced angles in the z chart.
    # Integer nodes and all projective cross products are verified after rounding.
    for u,v in json.loads((HOME4/'nodes.json').read_text()):yield u,v
def nodes(f,V,prec):
    U=pe._integer_form(V)[0]
    pairs=grid2()
    head=' '.join(format(k,'x') for row in U for entry in row for k in entry)+'\n'
    head+=' '.join(format(k,'x') for M in (f.H,f.K)for j in range(2)for l in range(5)for row in M for cell in row for k in cell[j][l])+'\n'
    samples=[];tried=0
    while len(samples)<298:
        chart=list(itertools.islice(pairs,298-len(samples)))
        tried+=len(chart)
        if tried>442 or not chart:raise ArithmeticError('sample budget')
        inp=head+''.join(f'{u:x} {v:x}\n'for u,v in chart)
        out=subprocess.run([str(HOME4/'stream'),str(prec)],input=inp,text=True,capture_output=True,check=True).stdout.splitlines()
        assert len(out)==len(chart)
        for (u,v),s in zip(chart,out):
            if s=='skip':continue
            l,h,e=[int(c,16)for c in s.split()]
            samples.append((v*v-u*u,u*v,l,h,e))
    return samples
def fixed_nodes():
    res=[]
    for i in range(-147,148):
        z=math.tan(i*math.pi/295)
        t=z/2+math.hypot(1,z/2)
        u,v=1<<16,round(t*(1<<16));g=math.gcd(u,v);res.append((u//g,v//g))
    for u,v in fast.grid():
        if (u,v) not in res:res.append((u,v))
        if len(res)==442:break
    assert len(set(res))==442 and min(min(z) for z in res)>0
    (HOME4/'nodes.json').write_text(json.dumps(res))
if __name__=='__main__':
    from targets import mp_target
    fixed_nodes()
    for tag in map(int,sys.argv[1:]):
        r,u,V,sg=makeproxy(mp_target(tag,100),27)
        f=fm.frame(V)
        t=now()
        psi=interpolate(nodes(f,V,1536))
        print(tag,now()-t,max(abs(x).bit_length()for x in psi),flush=True)
