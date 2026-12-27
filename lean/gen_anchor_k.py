"""Propose a table of 45 LU factorizations. All arithmetic is checked in Lean."""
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
def det(name,A,expr,val):
    n=len(A)
    u=[row[:] for row in A]
    l=g['eye'](n)
    for i in range(n):
        x=pow(u[i][i],-1,p)
        for j in range(i+1,n):
            h=x*u[j][i]%p
            l[j][i]=h
            u[j]=[(b-h*a)%p for a,b in zip(u[i],u[j])]
    mat(name+'L',l)
    mat(name+'U',u)
    write(f'''private theorem {name} : ({expr}).det = {val} :=
  check_lu ({expr}) {name}L {name}U _
    (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)
''')

write('''import SU8.AnchorData
import SU8.ResidueData

/-! Evaluation certificate for the bivariate determinant (4.1)
and the degree-nine minors following (4.2). -/
namespace SU8.AnchorK
open Matrix SU8 SU8.Anchor SU8.Residue SU8.Residue.Code
open SU8.ResidueData
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def V : Mat 8 := (247 : K) • AnchorData.X

theorem from_reflections : V = anchor 469 := by
  rw [V,AnchorData.X_reflections,smul_smul,show (247:K)*192 = 1 by decide +kernel,one_smul]

def l (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩
def h (i : Fin 4) : Fin 8 := ⟨i.val+4, by omega⟩

def block (A : Mat 8) (x y : K) : Mat 4 := Matrix.of fun i j =>
  A (l i) (l j) + x * A (l i) (h j) +
  y * (A (h i) (l j) + x * A (h i) (h j))

def peval (F : Mat 5) (x y : K) : K :=
  (List.ofFn fun i => y ^ i.val *
    (List.ofFn fun j => F i j * x ^ j.val).sum).sum

theorem peval_sum (F : Mat 5) (x y : K) :
    peval F x y = ∑ i, y ^ i.val * ∑ j, F i j * x ^ j.val := by
  simp only [peval,List.sum_ofFn]

def sd (F : Mat 5) (z : K) (first : Bool) (j : Fin 5) : K :=
  if first then (F 0 j + F 4 j) * (z^2 + 2) + (F 3 j - F 1 j) * z + 2 * F 2 j
  else (F 4 j - F 0 j) * z + F 1 j + F 3 j

def minor (F : Mat 5) (z : K) (removeZero : Bool) : Mat 6 :=
  Matrix.of fun i j =>
    let d := i.val % 3
    let e := j.val + (if removeZero then 1 else 0)
    if hh : d ≤ e ∧ e-d < 5 then sd F z (decide (i.val < 3)) ⟨e-d,hh.2⟩ else 0

theorem at_nat (a : List ℕ) (z : ℕ) :
    (L a).value.eval (z:K) = (run z a : K) := by
  change ((series a).map (Nat.castRingHom K)).eval ((Nat.castRingHom K) z) = _
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,run_eval]
  rfl
''')
mat('coeffs',g['fs'],'')
A=g['V']
for x in range(5):
    for y in range(5):
        M=[[(A[i][j]+x*A[i][j+4]+y*(A[i+4][j]+x*A[i+4][j+4]))%p
            for j in range(4)] for i in range(4)]
        det(f'f{x}{y}',M,f'block V {x} {y}',f'peval coeffs {x} {y}')
write('''theorem block_grid (i j : Fin 5) :
    (block V (i.val : K) (j.val : K)).det = peval coeffs (i.val : K) (j.val : K) := by
  fin_cases i <;> fin_cases j''')
for i in range(5):
    for j in range(5):write(f'  · exact f{i}{j}')
for k,b in [(0,'true'),(6,'false')]:
    for z in range(10):
        S,D=g['sd'](g['fs'],z)
        M=[row[:k]+row[k+1:] for row in (g['shift'](S,3)+g['shift'](D,3))]
        det(f'm{k}_{z}',M,f'minor coeffs {z} {b}',f'(run {z} M{k} : K)')
    write(f'''theorem grid_M{k} (i : Fin 10) :
    (minor coeffs (i.val : K) {b}).det = (L M{k}).value.eval (i.val : K) := by
  rw [at_nat]
  fin_cases i''')
    for z in range(10):write(f'  · exact m{k}_{z}')
write('end SU8.AnchorK')
(root / 'SU8' / 'AnchorK.lean').write_text(''.join(out))

