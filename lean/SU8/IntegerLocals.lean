import SU8.IntegerFixed
import SU8.IntegerFactors

/-! All local gates in physical order. We count variable points,
then the two fixed occurrences of the middle gate. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def localNum (v₀ : Packets p) : Fin 9 → Piece T :=
  let (u,v,w,a,_,_,_) := v₀
  ![(fullG (u 0)).kron ((redG (v 0)).kron (redG (w 0))),
    idleG.kron ((redG (v 1)).kron (redG (w 1))),
    idleG.kron ((redG (v 2)).kron (redG (w 2))),
    middleNum.kron ((redG (v 3)).kron (redG (w 3))),
    idleG.kron ((redG (v 4)).kron (redG (w 4))),
    middleNum.kron ((redG (v 5)).kron (fullG (u 1))),
    idleG.kron ((redG (v 6)).kron (yG (a 2))),
    idleG.kron ((redG (v 7)).kron (yG (a 3))),
    ((yG (a 0)).mul (zG (a 1))).kron ((fullG (u 2)).kron (fullG (u 3)))]

def locals : Fin 9 → ℕ := ![3,2,2,2,2,2,2,2,4]
def halves : Fin 9 → ℕ := ![0,0,0,1,0,1,0,0,0]

theorem local_spec (v₀ : Packets p) (i : Fin 9) : Spec p (locals i) (halves i)
    (localNum v₀ i) (K (table v₀) i) := by
  rcases v₀ with ⟨u,v,w,a,b,c,f⟩
  fin_cases i <;> simp [localNum,locals,halves,K,local8,table]
  · exact (fullG_spec (u 0)).kron ((redG_spec (v 0)).kron (redG_spec (w 0)))
  · exact (idle_spec p).kron ((redG_spec (v 1)).kron (redG_spec (w 1)))
  · exact (idle_spec p).kron ((redG_spec (v 2)).kron (redG_spec (w 2)))
  · exact (middle_spec p).kron ((redG_spec (v 3)).kron (redG_spec (w 3)))
  · exact (idle_spec p).kron ((redG_spec (v 4)).kron (redG_spec (w 4)))
  · exact (middle_spec p).kron ((redG_spec (v 5)).kron (fullG_spec (u 1)))
  · exact (idle_spec p).kron ((redG_spec (v 6)).kron (yG_spec (a 2)))
  · exact (idle_spec p).kron ((redG_spec (v 7)).kron (yG_spec (a 3)))
  · exact ((yG_spec (a 0)).mul (zG_spec (a 1))).kron ((fullG_spec (u 2)).kron (fullG_spec (u 3)))

end SU8.IntegerVerifier
