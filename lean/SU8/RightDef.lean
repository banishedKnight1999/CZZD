import SU8.Cartan

open Matrix SU8.Word SU8.Cartan
open scoped Kronecker
noncomputable section
namespace SU8.RightAlignment

/-- The simultaneous rotations and the strict Gram separation in (8.1). -/
def good (H : Pair) : Prop :=
  ∃ (A r : Single), A ∈ SU B ∧ r ∈ SU B ∧
    (let K := (Aᴴ ⊗ₖ (1:Single))*H*(A ⊗ₖ (1:Single))
     let C := K.submatrix (Prod.mk (0:B)) (Prod.mk (0:B))
     let D := K.submatrix (Prod.mk (1:B)) (Prod.mk (1:B))
     (C*Cᴴ)*r = r*(Cᴴ*C) ∧ (D*Dᴴ)*r = r*(Dᴴ*D) ∧
       (trace (r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D)

end SU8.RightAlignment
