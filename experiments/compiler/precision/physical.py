from r4 import *
import subprocess
here=base/'precision'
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

def solve(R,p):
    # Deepen Bernstein subdivision on the clustered near-degenerate cubic.
    start=now()
    V,f,sg=accelerated.proxyframe(R,p)
    ax=now()
    from proposal import projected
    tape.selections=lambda f,S:projected(f,S,p)
    tape.prepass._MAX_UPDATES=64
    for bits in (5*p+440,8*p+640):
        for x,y,w in tape.candidates(f,bits):
            print('candidate',w['seed'],w['updates'],bits,now()-ax,flush=True)
            check=now()
            assert lift.replay(f,w)==(x,y)
            adj=adjcheck(f,w,max(5600,76*(p+48)))
            print('adjugate',adj,now()-check,flush=True)
            comp=now()
            blob,info=quickrecovery.compile_box(R,F(1,1<<p),V,x,y,F(1,1<<(p+37)),working_bits=max(2100,22*p+1200))
            end=now()
            return blob,dict(witness=w,adj=adj,report=info,signs=sg,total_s=end-start,proxy_s=ax-start,axis_s=check-ax,lift_s=comp-check,word_s=end-comp,subdivision=p+83,max_updates=64)
    raise ValueError('No root found')
