"""Reproduce Lean input data and the independently checked carry-free certificates.
Defaults to the bundled tools/certify.py. Optional first argument overrides it.
This generator proposes data. Only checked equalities in SU8/ResidueData.lean
are proved. In particular, generator correctness is not a premise of Lean.
"""
import sys,runpy
from pathlib import Path
from functools import reduce
if len(sys.argv) > 2:
    raise SystemExit("Usage: python3 -BS gen_residue.py path/to/selection_review/certify.py")
p = 1009
g = runpy.run_path(sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).with_name("tools") / "certify.py"))
c = g.copy()

# Untrusted reconstruction of the lists. Compute all 655 nodes and check
# interpolants on unused nodes here. Lean statements do not depend on this
# script, on the interpolation tests, or on the value of an assertion flag.
nodes = [g["at"](j) for j in range(655)]
tables = (
    ("Z", 630, 0), ("Q", 36, 0), ("H", 36, 0), ("X", 12, 0),
    ("B", 3, 0), ("L", 6, 0), ("J", 24, 0), ("TB", 297, 34), ("TA", 315, 36)
)
for j, (key, deg, pad) in enumerate(tables):
    vals = [(row[j] * pow(row[5], pad, p)) % p for row in nodes]
    c[key] = g["interp"](vals[:deg + 1])
    assert all(g["ev"](c[key], x) == y for x, y in enumerate(vals))
c["R"] = g["times"](c["Q"], c["H"])
q2 = g["power"](c["Q"], 2)
den = g["times"](g["power"](c["Q"], 6), g["power"](c["H"], 2))
c["S342"], r = g["divide"](c["Z"], den)
assert not r
c["S"], r = g["divide"](g["times"](c["S342"], c["aa"]), q2)
assert not r

# Natural-number lift, with separate nonnegative correction polynomials
# used to justify modular identities via the carry-free substitution.
def trim(v):
    while v and v[-1]==0:v.pop()
    return v
def mod(v):return trim([x%p for x in v])
def add(a,b):return trim([x+y for x,y in zip(a+[0]*len(b),b+[0]*len(a))])
def neg(a):return [-x for x in a]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return trim(v)
def xd(a):return [i*x for i,x in enumerate(a) if i]
def bezout(a,b):
    u,v,w,z=[1],[],[],[1]
    a,b=mod(a),mod(b)
    while b:
        q,r=c['divide'](a,b)
        a,b=b,r
        u,v=v,mod(sub(u,mul(q,v)))
        w,z=z,mod(sub(w,mul(q,z)))
    assert len(a)==1
    h=pow(a[0],-1,p)
    return mod(mul([h],u)),mod(mul([h],w))
def poly(name,a):
    assert all(x>=0 for x in a)
    s=',\n    '.join(','.join(map(str,a[j:j+12])) for j in range(0,len(a),12))
    write(f"def {name} : List ℕ :=\n  [{s}]\n")
def cert(A,B):
    d=sub(A,B)
    assert mod(d)==[]
    left=trim([max(0,-k//p) for k in d])
    right=trim([max(0,k//p) for k in d])
    assert sum(A)+p*sum(left)<2**256
    return left,right

dest=Path(__file__).with_name("SU8") / "ResidueData.lean"
out=[]
def write(s):out.append(s+'\n')
nums={}
def register(name,x,meta=True):
    nums[name]=x
    poly(name,x)
    if meta:
        n,v=len(x)-1,x[-1]
        write(f"""theorem {name}_profile : (L {name}).value.natDegree = {n} ∧
    (L {name}).value.leadingCoeff = (({v} : ℕ) : K) :=
  metadata {name} {n} {v} (by decide +kernel) (by decide +kernel) (by decide +kernel)\n""")
def expr(name):
    if name=="fermat":return "(A (P (L [0,1]) 1009) (L [0,1008]))"
    if name.startswith('d_'):return '(D '+name[2:]+')'
    return '(L '+name+')'
def cop(a,b):
    def ar(k):return xd(nums[k[2:]]) if k.startswith('d_') else nums[k]
    n=f"{a}_{b}"
    x,y=ar(a),ar(b)
    u,v=bezout(x,y)
    l,r=cert(add(mul(u,x),mul(v,y)),[1])
    for s,w in zip('uvlr',[u,v,l,r]): poly(n+s,w)
    write(f"""theorem coprime_{n} : IsCoprime {expr(a)}.value {expr(b)}.value :=
  Code.coprime {expr(a)} {expr(b)} {n}u {n}v {n}l {n}r (by decide +kernel)\n""")
def ident(n,a,b,x,y):
    l,r=cert(x,y)
    poly(n+'l',l)
    poly(n+'r',r)
    write(f"""theorem {n} : ({a}).value = ({b}).value :=
  equal_mod ({a}) ({b}) {n}l {n}r (by decide +kernel)\n""")
write('''import SU8.Residue
/-!
Fixed coefficient data and checked witnesses for the anchor over F_1009.
Input lists use ascending coefficients. The certificates cover arithmetic *on*
these lists. They do not assert equality to a separately defined circuit map.
-/
namespace SU8.ResidueData
open SU8.Residue SU8.Residue.Code Polynomial
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
''')
for k in ('M0','M6','be','bh'):
    register(k,c[k])
cop("M0","M6")
cop("be","bh")
for name,k in zip(('Pi0','Q','E','X2','B0','Lam','Disc','T1','T0','AA','R','Raw','S'),
                  ('Z','Q','H','X','B','L','J','TB','TA','aa','R','S342','S')):
    register(name,c[k])
ident("product_R","M (L Q) (L E)","L R",mul(nums['Q'],nums['E']),nums['R'])
ident("division_one","M (M (P (L Q) 6) (P (L E) 2)) (L Raw)","L Pi0",
      reduce(mul,[nums['Q']]*6+[nums['E']]*2+[nums['Raw']]),nums['Pi0'])
ident("division_two","M (L Raw) (L AA)","M (P (L Q) 2) (L S)",
      mul(nums['Raw'],nums['AA']),reduce(mul,[nums['Q']]*2+[nums['S']]))
register('W',[4,0,1])
for k in ('d_R','Lam','Disc','X2','W'):cop('R',k)
for k in ('d_S','W','R','X2','B0','Lam','Disc','T1','T0','AA'):cop('S',k)
nums['fermat']=[0,1008]+[0]*1007+[1]
cop('S','fermat')
write('''
theorem factorization_D9 :
    (L Pi0).value * (L AA).value = (L Q).value ^ 8 * (L E).value ^ 2 * (L S).value := by
  have h := division_one
  have h' := division_two
  simp only [Code.eval_mul,Code.eval_pow] at h h'
  exact regroup (L Q).value (L E).value (L Raw).value _ _ _ h h'

theorem D14 : IsCoprime (L R).value
    (derivative (L R).value * (L Lam).value * (L Disc).value * (L X2).value * (L W).value) := by
  rw [← Code.eval_der]
  exact ((((coprime_R_d_R.mul_right coprime_R_Lam).mul_right
      coprime_R_Disc).mul_right coprime_R_X2).mul_right coprime_R_W)

theorem D15 : IsCoprime (L S).value
    (derivative (L S).value * (L W).value * (L R).value * (L X2).value *
      (L B0).value * (L Lam).value * (L Disc).value * (L T1).value *
      (L T0).value * (L AA).value) := by
  rw [← Code.eval_der]
  exact (((((((((coprime_S_d_S.mul_right coprime_S_W).mul_right coprime_S_R).mul_right
      coprime_S_X2).mul_right coprime_S_B0).mul_right coprime_S_Lam).mul_right
      coprime_S_Disc).mul_right coprime_S_T1).mul_right coprime_S_T0).mul_right coprime_S_AA)

theorem sqfree_R : Squarefree (L R).value := by
  apply Polynomial.Separable.squarefree
  rw [separable_def,← Code.eval_der]
  exact coprime_R_d_R

theorem sqfree_S : Squarefree (L S).value := by
  apply Polynomial.Separable.squarefree
  rw [separable_def,← Code.eval_der]
  exact coprime_S_d_S

theorem no_base_root (z : K) : (L S).value.eval z ≠ 0 := by
  apply no_zeros _ z
  rw [← fermat_value]
  exact coprime_S_fermat
''')
def check_res(f,g,label):
    a,b=nums[f],nums[g]
    d,e=len(a)-1,len(b)-1
    u=c['shift'](a,e)+c['shift'](b,d)
    l=c['eye'](d+e)
    for i in range(d+e):
        x=pow(u[i][i],-1,p)
        for j in range(i+1,d+e):
            h=x*u[j][i]%p
            l[j][i]=h
            u[j]=[(b-h*a)%p for a,b in zip(u[i],u[j])]
    for k,m in zip(('L','U'),(l,u)):
        s=',\n    '.join('['+','.join(map(str,r))+']' for r in m)
        write(f"def {label}{k} : Mat {d+e} := fromRows _\n  [{s}]\n")
    det=c['res'](a,b)
    for i in range(d+e):
        write(f"private theorem {label}_row{i} : lu_row (ascSylvester {d} {e} {f} {g}) {label}L {label}U {i} = true := by decide +kernel")
    cases='\n'.join(f"    · exact {label}_row{i}" for i in range(d+e))
    write(f'''theorem {label} : (ascSylvester {d} {e} {f} {g}).det = {det} :=
  by
  apply check_lu _ {label}L {label}U _
  · intro i
    fin_cases i
{cases}
  · decide +kernel
''')
check_res('M0','M6','singularity')
check_res('be','bh','vertical')
register('Binf',[676,956,979,349])
register('R2',[924,465,968])
check_res('Binf','R2','remainderRes')
write('''theorem projection : (349 : K)^70 * (ascSylvester 3 2 Binf R2).det = 649 := by
  rw [remainderRes]
  decide +kernel
''')
write('''theorem no_rational_root (p : ℤ[X]) (hlead : (p.leadingCoeff : K) ≠ 0)
    (c : K) (hc : c ≠ 0)
    (hred : p.map (Int.castRingHom K) = C c * (L S).value) (x : ℚ) :
    aeval x p ≠ 0 := by
  apply rational_obstruction (Int.castRingHom K) p hlead _ x
  intro z
  rw [hred,Polynomial.eval_mul,eval_C]
  exact mul_ne_zero hc (no_base_root z)
''')
cop('Lam','fermat')
write('''theorem no_lambda_root (z : K) : (L Lam).value.eval z ≠ 0 := by
  apply no_zeros _ z
  rw [← fermat_value]
  exact coprime_Lam_fermat

noncomputable def excludedR : K[X] :=
  (L Lam).value * (L Disc).value * (L X2).value * (L W).value

noncomputable def excludedS : K[X] :=
  (L W).value * (L R).value * (L X2).value * (L B0).value * (L Lam).value *
    (L Disc).value * (L T1).value * (L T0).value * (L AA).value
''')
for n,label in (('R','D14'),('S','D15')):
    write(f'''theorem lift_{label} (p q : ℤ[X]) (hp : (p.leadingCoeff : K) ≠ 0)
    (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ep : p.map (Int.castRingHom K) = C u * (L {n}).value)
    (eq : q.map (Int.castRingHom K) = C v * excluded{n}) :
    IsCoprime (p.map (algebraMap ℤ ℚ))
      (derivative (p.map (algebraMap ℤ ℚ)) * q.map (algebraMap ℤ ℚ)) := by
  apply lift_bad_locus p q (Int.castRingHom K) hp _ _ u v hu hv ep eq
  simpa only [excluded{n},mul_assoc] using {label}
''')

def zinfty(t):
    h=g['h']
    mul,sc,add,sub,mod,tr,traceprod,R,marker=[g[k] for k in ('mul','sc','add','sub','mod','tr','traceprod','R','marker')]
    x=[(t*a+b)%1009 for a,b in zip(g['e'],g['yhor'](0))]
    H,G,K,J=g['spinblocks'](x)
    A=mod(sc(h,add(K,G)))
    B=mod(sc(h,sub(K,G)))
    D=mod(sub(mul(A,A),mul(B,B)))
    D1=mod(sub(mul(A,B),mul(B,A)))
    s=h*tr(D)%1009
    q=h*(s*s-h*(traceprod(D,D)+traceprod(D1,D1)))%1009
    R.q=q
    def wrap(U,V):return [[R(x,y)for x,y in zip(r,s)]for r,s in zip(U,V)]
    L0=wrap(mod(sub(sc(s,A),add(mul(A,D),mul(B,D1)))),A)
    L1=wrap(mod(sub(sc(s,B),add(mul(A,D1),mul(B,D)))),B)
    r=marker(L0,L1,1)
    return (r.a*r.a-q*r.b*r.b)%1009
z=g['interp']([zinfty(i) for i in range(73)])
q,r=g['divide'](z,[676,956,979,349])
assert z[-1]==921 and r==nums['R2']
register('Zinf',z)
register('quot_inf',q)
ident('remainder_A9','L Zinf','A (M (L Binf) (L quot_inf)) (L R2)',
      z,add(mul(nums['Binf'],q),r))
cop('Binf','Zinf')
register('Ah',g['Ahat'](g['fs']))
register('Ahbar',g['Ahat'](g['fsbar']))
ident('AA_factor','M (L Ah) (L Ahbar)','L AA',mul(nums['Ah'],nums['Ahbar']),nums['AA'])
cop('S','d_Pi0')
quot,rem=g['divide'](nums['Pi0'],nums['S'])
assert not rem
register('PiQuot',quot)
ident('multiple','M (L S) (L PiQuot)','L Pi0',mul(nums['S'],quot),nums['Pi0'])
write('''
theorem projection_at_S : (L S).value ∣ (L Pi0).value ∧
    IsCoprime (L S).value (derivative (L Pi0).value) := by
  constructor
  · refine ⟨(L PiQuot).value,?_⟩
    rw [← Code.eval_mul,multiple]
  · rw [← Code.eval_der]
    exact coprime_S_d_Pi0

theorem simple_projection_root {F : Type*} [Field F] [Algebra K F] (x : F)
    (hx : aeval x (L S).value = 0) :
    aeval x (L Pi0).value = 0 ∧ aeval x (derivative (L Pi0).value) ≠ 0 := by
  refine ⟨?_,avoid projection_at_S.2 hx⟩
  obtain ⟨a,ha⟩ := projection_at_S.1
  rw [ha, map_mul,hx,zero_mul]

theorem lift_projection (p q : ℤ[X]) (hp : (p.leadingCoeff : K) ≠ 0)
    (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ep : p.map (Int.castRingHom K) = C u * (L S).value)
    (eq : q.map (Int.castRingHom K) = C v * (L Pi0).value) :
    IsCoprime (p.map (algebraMap ℤ ℚ)) (derivative (q.map (algebraMap ℤ ℚ))) := by
  rw [derivative_map]
  apply lift_scaled p (derivative q) (Int.castRingHom K) hp _ _ u v hu hv ep _ projection_at_S.2
  rw [← derivative_map,eq,derivative_mul,derivative_C,zero_mul,zero_add]
''')
write('end SU8.ResidueData')
dest.write_text(''.join(out))

