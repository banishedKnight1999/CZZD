import SU8.LeftFull
import SU8.RightJoin
import SU8.Outside

/-! # Unconditional coverage of the compensated eight-layer decoder
The admissible targets are exactly the complex 8 by 8 determinant-one
unitaries. No root selector or genericity hypothesis is supplied by the caller.
-/
open Matrix SU8.Word SU8.Reconstruct SU8.CenterBridge SU8.ExteriorPhase
noncomputable section
namespace SU8.Coverage

theorem left : Left := @LeftFull.complete
theorem right : Right := RightJoin.complete

/-- This strengthened interface returns the boundaries for the input
blocks themselves. They share a diagonal and both meridians. -/
theorem boundaries : ExactOutside AxisTheorem.generators := exact_outside left right

/-- Discharge the exact hypothesis of the previous reduction. -/
theorem outside : OutsideCover AxisTheorem.generators := weaken boundaries

/-- Eight layers, with equality in SU(8) including the scalar phase. -/
theorem eight (U : Gate) (hu : U ∈ SU T) : ∃ x : QIS63, decode x = U :=
  direct boundaries U hu

theorem iff_special (U : Gate) : (∃ x : QIS63, decode x = U) ↔ Uᴴ * U = 1 ∧ U.det = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact decode_special x
  · intro h
    apply eight
    rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
    exact h

theorem image : Set.range decode = (SU T : Set Gate) := by
  ext U
  change (∃ x : QIS63, decode x = U) ↔ U ∈ SU T
  rw [iff_special,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]

/-- The same conclusion with elements of the special unitary group as codomain. -/
def asSU (x : QIS63) : SU T :=
  ⟨decode x,by rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
               exact decode_special x⟩

theorem surjective : Function.Surjective asSU := by
  intro U
  obtain ⟨x,h⟩ := eight U.val U.property
  exact ⟨x,Subtype.ext h⟩

end SU8.Coverage
