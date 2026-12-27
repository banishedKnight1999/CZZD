import SU8.Exclusion
import SU8.Quartic
open SU8.Marker SU8.Fiber SU8.Global SU8.Finite SU8.Exclusion
open SU8.Elimination SU8.Physical SU8.Recover
noncomputable section
namespace SU8.SelectionBound

theorem coefficients (U : M8) : Represents U (Quartic.coefficients U) := by
  intro t c d
  have h := Quartic.coefficient_forms U t c d
  by_cases hc : c = 0 <;> simpa only [line,scale,hc,if_true,if_false] using h

theorem nonsingular {U : M8} (hu : Un U) (hk : deltaK (Quartic.coefficients U) ≠ 0) :
    Regular U := regular hu (coefficients U) hk

/-- Proposition 4.3 in the target chart, including the physical test
and recovery. No existential assumptions on balanced inputs or roots. -/
theorem four_tests {U : M8} {E : Triple} (hu : Un U) (D : Forms U E)
    (ht : transversal U) (hk : deltaK (Quartic.coefficients U) ≠ 0)
    (hb : vertical D ≠ 0) (hp : (projection D).eval 0 ≠ 0) :
    (positiveRoots (projection D)).card ≤ 648 ∧ (∀ t, (inputs D t).card ≤ 3) ∧
    (∃ t ∈ positiveRoots (projection D), ∃ z ∈ inputs D t, Pass E (SU8.Finite.cross U t z)) ∧
    (∀ t, ∀ z ∈ inputs D t, Pass E (SU8.Finite.cross U t z) → solution U E t z) :=
  finite_reconstruction hu D ht (nonsingular hu hk) hb hp

def forms (U : M8) := Classical.choice (build U AxisTheorem.generators)

theorem selection {U : M8} (hu : Un U) (ht : transversal U)
    (hk : deltaK (Quartic.coefficients U) ≠ 0)
    (hb : vertical (forms U) ≠ 0) (hp : (projection (forms U)).eval 0 ≠ 0) :
    let D := forms U
    let E := AxisTheorem.generators
    (positiveRoots (projection D)).card ≤ 648 ∧ (∀ t, (inputs D t).card ≤ 3) ∧
      ∃ t ∈ positiveRoots (projection D), ∃ z ∈ inputs D t,
        Pass E (SU8.Finite.cross U t z) ∧ solution U E t z := by
  obtain ⟨a,b,⟨t,h₁,z,h₂,h₃⟩,h₄⟩ := four_tests hu (forms U) ht hk hb hp
  exact ⟨a,b,t,h₁,z,h₂,h₃,h₄ t z h₂ h₃⟩

end SU8.SelectionBound
