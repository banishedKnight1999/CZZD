"""Write arithmetic witnesses only. Lean checks the complete Schur tree."""
from pathlib import Path
import runpy
root = Path(__file__).resolve().parent
g = runpy.run_path(str(root / "tools" / "certify.py"))
p = 1009
out = []
def write(s):out.append(s+"\n")
def mat(name,A,vis='private '):
    s=',\n    '.join('['+','.join(map(str,r))+']' for r in A)
    write(f"{vis}def {name} : Mat {len(A)} := fromRows _\n  [{s}]\n")
def rows(name,check,header,proof):
    for i in range(8):
        write(f'private theorem {name}R{i} : {check} {i} = true := by decide +kernel')
    write(f'{header} := by\n  apply {proof}\n  intro i\n  fin_cases i')
    for i in range(8):write(f'  · exact {name}R{i}')
    write("")
def mult(name,a,b,c,vis='private '):
    rows(name,f'rowcheck {a} {b} {c}',f'{vis}theorem {name} : {a} * {b} = {c}',
         f'mul_check {a} {b} {c}')
def det(name,A):
    u=[row[:] for row in A]
    l=g['eye'](8)
    for i in range(8):
        x=pow(u[i][i],-1,p)
        for j in range(i+1,8):
            h=x*u[j][i]%p
            l[j][i]=h
            u[j]=[(b-h*a)%p for a,b in zip(u[i],u[j])]
    mat(name+'L',l)
    mat(name+'U',u)
    rows('det'+name,f'lu_row {name} {name}L {name}U',
         f'theorem d{name.lower()} : {name}.det = 1',
         f'check_lu {name} {name}L {name}U 1')
    # The last goal, the product of diagonal entries, is closed separately.
    block=out[-12:]
    del out[-12:]
    write(''.join(block).replace('  intro i','  · intro i').replace('  fin_cases i','    fin_cases i').replace('  · exact','    · exact')+'  · decide +kernel\n')
def matrix(name,k,twist):
    V=g['data'](k)
    A=g['mod'](g['sc'](twist,V))
    mat(name,A,'')
    mat(name+'V',V)
    vectors=[[-k,-k,1,k,-k,-k,k,-k],[k,-1,-1,k,-1,1,k,-1],
             [k,1,1,k,-k,1,k,-k],[k,-1,-k,-k,k,1,1,1]]
    U=g['eye'](8)
    label='469' if k>0 else '(-469)'
    prev=f'(reflect {label} 0)'
    for i,v in enumerate(vectors):
        w=[x if abs(x)==1 else -x for x in v]
        U=g['mod'](g['sub'](U,g['sc'](757,g['mul']([[x]for x in v],g['mul']([w],U)))))
        if i:
            m=name+str(i) if i<3 else name+'V'
            if i<3:mat(m,U)
            mult(f'{name}m{i}',f'(reflect {label} {i})',prev,m)
            prev=m
    write(f'''theorem {name}_reflections : {name} = ({twist} : K) • anchor {label} := by
  rw [anchor,{name}m1,{name}m2,{name}m3]
  have h : ∀ i j : Fin 8, {name} i j = ({twist} : K) * {name}V i j := by decide +kernel
  exact Matrix.ext fun i j => h i j
''')
    det(name,A)
    return A
def tree(A,name):
    n=len(A)
    if not n:return ('Anchor.empty',1)
    if name!='X':mat(name,A)
    value=1
    branches=[]
    for tag,t in [('p',1),('m',-1)]:
        a=(1+t*A[0][0])%p
        r=t*pow(a,-1,p)%p
        B=[[(A[i][j]-r*A[i][0]*A[0][j])%p for j in range(1,n)] for i in range(1,n)]
        child,y=tree(B,name+tag)
        value=value*pow(a,2**(n-1),p)*y%p
        branches.append((r,child))
    first,second=branches
    write(f'''private theorem verify{name} : charts {name} = {value} :=
  step {name} {first[0]} {second[0]} {first[1]} {second[1]}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
    return ('verify'+name,value)

write('''import SU8.Anchor

/-! Explicit anchor and 256 sign choices. The inverse-transpose argument
checks all 256 conjugate charts as well. -/
namespace SU8.AnchorData
open Matrix SU8 SU8.Anchor SU8.Residue
open scoped Matrix
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
''')
X=matrix("X",469,192)
Y=matrix("Y",-469,247)
mult("xy","Yᵀ","X","1","")
t,num=tree(X,"X")
assert num==553
write('''theorem prod : charts X = 553 := verifyX

theorem every_chart (s : Fin 8 → Bool) :
    IsUnit (1 + Proxy.signs K s * X) ∧ IsUnit (1 + Proxy.signs K s * Y) :=
  both_signs (n:=7) X Y xy verifyX s

end SU8.AnchorData''')
(root / 'SU8' / 'AnchorData.lean').write_text(''.join(out))

