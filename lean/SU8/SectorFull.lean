import SU8.SectorBasis
import SU8.SectorFinish

open Matrix SU8.Word SU8.Reconstruct
open scoped Kronecker
noncomputable section
namespace SU8.Sectors

/-- (7.12) in three left layers, including the middle missing edge. -/
theorem simple_left (A : D) (e : Circle) (ha : A ∈ SU P) :
    TripleLeft A ((y e ⊗ₖ (1:M)) * (Aᵀ)ᴴ) := by
  obtain ⟨H,T,U,m,o,r,n,k,hh,he⟩ := transform_exists A ha
  exact assembled ha hh e he

end SU8.Sectors
