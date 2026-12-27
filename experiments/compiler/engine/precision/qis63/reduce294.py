"""Check the generic witness and perform the certified algebraic degree reduction.
Run inside SU8_Assurance with sibling SU8_QIS_v2_1, or set SU8_SRC to the latter.
"""
import sys, os, json
from pathlib import Path
from hashlib import sha256
base=Path(os.getenv('SU8_SRC',Path(__file__).resolve().parents[2]/'SU8_QIS_v2_1'))
sys.path.insert(0,str(base))
from selector import projection as pr, forms as fm, perturb as pe
from selector.fibers import _integer
from author_qis._flint_ctypes import PolynomialRing_fmpz_mpoly
P=pr._Poly
N=P([1,0,1])

def spinor(U):
    def val(y):
        rows=[]
        for (u,v) in [(1,y),(-y,1)]:
            c=pe._interpolate([pe._det([
                [u*U[i][j]+v*U[i+4][j]+a*(u*U[i][j+4]+v*U[i+4][j+4])
                  for j in range(4)] for i in range(4)]) for a in range(5)],0)
            rows+=pe._rows(c,4,pe._G())
        return pe._det(rows)
    coeff=pe._interpolate([val(i) for i in range(33)],0)
    x,y=[P([v[j] for v in coeff]).exact(N**4) for j in (0,1)]
    return (x*x+y*y).primitive()

def special(f,arr,anchor=False):
    ring=PolynomialRing_fmpz_mpoly(2)
    t,y=ring.gens()
    H,K=fm.blocks(f,t,y,lambda x:ring(_integer(x)))
    D=fm.prod(fm.adj(K),K)
    Q,L=fm.polar(K)
    s=sum(D[i][i][0] for i in range(4))
    arr['d']=fm.coefficients(4*s*s-4*Q,4)
    xs=f.axis((ring(1),t),(ring(1),y))
    arr['x2']=fm.coefficients(sum(x*x for x in xs),2)
    def proj(m):
        A,u,_=pr._prepare([arr['B'],arr[m]])
        assert u
        rank,res=pr._rank_minor(*A)
        assert rank==3
        return res.primitive()
    return proj('q'),proj('d'),(proj('x2') if anchor else None),proj('Z')

def witness(arr,Q,D,X):
    from sympy.polys.galoistools import gf_sqf_list, gf_gcd, gf_monic
    from sympy.polys.domains import ZZ
    p=1009
    def mod(poly):
        c=[a%p for a in poly.primitive().coeffs()][::-1]
        assert c[0]
        return gf_monic(c,p,ZZ)[1]
    B=pr._prepare([arr['B']])[0][0]
    disc=pr._rank_minor(B,[v*pr._constant(k) for k,v in enumerate(B) if k])[1]
    R=mod(Q*D)
    assert len(R)==145 and all(m==1 for _,m in gf_sqf_list(R,p,ZZ)[1])
    for poly in (B[3],disc,N,X):
        assert len(gf_gcd(R,mod(poly),p,ZZ))==1
    return {'p':p,'Q_times_D_degree':144,'squarefree':True,
            'gcd_degrees_with_lead_discriminant_norm_x2':[0]*4}

def quotient(C,n):
    coeff=C.primitive().coeffs()
    assert len(coeff)==2*n+1 and coeff[0]
    assert all(coeff[i]==(-1)**i*coeff[2*n-i] for i in range(2*n+1))
    z=P([0,1])
    a,b=P(),P()
    for c in coeff[:n:-1]:
        a,b=P([c])+z*a+b,a
    psi=(P([coeff[n]])+z*a+b+b).primitive().coeffs()
    if psi[-1]<0:psi=[-x for x in psi]
    assert len(psi)==n+1
    return psi

def reduce(V,check_anchor=False):
    cert=pe.four_certificate(V)
    if not cert['passed']:raise ValueError('regularize the unitary first')
    f=fm.frame(V)
    arr=fm.build(f)
    Q,D,X,Pi=special(f,arr,check_anchor)
    A=spinor(pe._integer_form(V)[0])
    info={'four_tests':True,'degrees':[x.degree for x in (Pi,Q,D,A)]}
    if check_anchor:info['generic_witness']=witness(arr,Q,D,X)
    assert Pi.degree==1296 and Q.degree==D.degree==72 and A.degree==48
    reduced=Pi.exact((Q**6)*(D**2)*(N**18))
    psi342=quotient(reduced,342)
    reduced2=(reduced*A).exact(Q**2)
    psi=quotient(reduced2,294)
    info.update(quotients=[len(psi342)-1,len(psi)-1],
        height_bits=max(a.bit_length() for a in psi),
        sha256=sha256(''.join(hex(a)+'\n' for a in psi).encode()).hexdigest())
    return psi,info

if __name__=='__main__':
    from argparse import ArgumentParser
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--target',type=Path)
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    V=fm.from_target(json.loads(args.target.read_text())) if args.target else pe.anchor()
    coeff,info=reduce(V,not args.target)
    if args.out:
        with args.out.open('x') as fp:fp.writelines(hex(i)+'\n' for i in coeff)
    print(json.dumps(info,indent=2))
