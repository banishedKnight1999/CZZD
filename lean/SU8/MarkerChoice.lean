import SU8.MarkerSupports

/-! The factored marker proves that a support passes. Test
the four coordinate choices in quaternion order, followed by pairs. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
theorem has_trial (hc : Cases r x y z) :
    ∃ i, accepts r (signs x y z) i := by
  rcases hc with h|h|h|h|h|h|h
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · rcases phase_cases x y h with e|e|e|e
    · refine ⟨4,?_⟩
      change x.val * conj y.val * z.val = conj x.val * y.val * z.val
      rw [e]
    · refine ⟨5,?_⟩
      change x.val * conj y.val * z.val = -(conj x.val * y.val * z.val)
      rw [e,neg_mul]
    · refine ⟨6,?_⟩
      change x.val * y.val * conj z.val = conj x.val * conj y.val * conj z.val
      rw [e]
    · refine ⟨7,?_⟩
      change x.val * y.val * conj z.val = -(conj x.val * conj y.val * conj z.val)
      rw [e,neg_mul]
  · rcases phase_cases x z h with e|e|e|e
    · refine ⟨8,?_⟩
      change x.val * y.val * conj z.val = conj x.val * y.val * z.val
      linear_combination y.val * e
    · refine ⟨9,?_⟩
      change x.val * y.val * conj z.val = -(conj x.val * y.val * z.val)
      linear_combination y.val * e
    · refine ⟨10,?_⟩
      change x.val * conj y.val * z.val = conj x.val * conj y.val * conj z.val
      linear_combination conj y.val * e
    · refine ⟨11,?_⟩
      change x.val * conj y.val * z.val = -(conj x.val * conj y.val * conj z.val)
      linear_combination conj y.val * e
  · rcases phase_cases y z h with e|e|e|e
    · refine ⟨12,?_⟩
      change x.val * y.val * conj z.val = x.val * conj y.val * z.val
      linear_combination x.val * e
    · refine ⟨13,?_⟩
      change x.val * y.val * conj z.val = -(x.val * conj y.val * z.val)
      linear_combination x.val * e
    · refine ⟨14,?_⟩
      change conj x.val * y.val * z.val = conj x.val * conj y.val * conj z.val
      linear_combination conj x.val * e
    · refine ⟨15,?_⟩
      change conj x.val * y.val * z.val = -(conj x.val * conj y.val * conj z.val)
      linear_combination conj x.val * e

theorem first (h : Cases r x y z) :
    ∃ i : Fin 16, Earliest id (accepts r (signs x y z)) i :=
  earliest_exists id (Set.toFinite _) (has_trial h)

def select (r : Rv) (x y z : Circle) (h : Cases r x y z) := (first h).choose

theorem select_eq (h : Cases r x y z) (i : Fin 16) :
    select r x y z h = i ↔ accepts r (signs x y z) i ∧ ∀ j, accepts r (signs x y z) j → i ≤ j := by
  constructor
  · rintro rfl;exact (first h).choose_spec
  intro t; exact (first h).choose_spec.unique Function.injective_id t

end SU8.SharedGate
