import SU8.LeastChoice
import SU8.Rotation

/-! Lexicographically first square and fourth roots of a phase.
These choices use exact coordinates, including at minus one. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open SU8.Word SU8.Reconstruct
open scoped ComplexConjugate
variable {D : Type} {F : Domain D} {z w : D → Circle} {a b : D → Full}

def rootChoice (n : ℕ) (z : Circle) (x : Circle) := x.val^n = z.val

theorem root_test (n : ℕ) (h : Ok F z) : Formula F (fun d => rootChoice n (z d)) := by
  intro J G e x t u
  exact (u.val.pow n).eq (h.val.pull t)

theorem square_choice (z : Circle) : ∃ x, Earliest phaseKey (rootChoice 2 z) x := by
  obtain ⟨w,h⟩ := Rotation.circle_root z
  exact earliest_exists _ (finite_power 2 (by decide) z.val) ⟨w,(pow_two _).trans h⟩

theorem fourth_choice (z : Circle) : ∃ x, Earliest phaseKey (rootChoice 4 z) x := by
  obtain ⟨v,h⟩ := Rotation.circle_root z
  obtain ⟨w,g⟩ := Rotation.circle_root v
  apply earliest_exists _ (finite_power 4 (by decide) z.val)
  exact ⟨w,by rw [show w.val^4=w.val*w.val*(w.val*w.val) by ring,g,h]⟩

def sqrtPhase (z : Circle) := (square_choice z).choose
def fourthPhase (z : Circle) := (fourth_choice z).choose

theorem sqrtPhase_square (z : Circle) : (sqrtPhase z).val * (sqrtPhase z).val = z.val :=
  (pow_two _).symm.trans (square_choice z).choose_spec.1

theorem fourthPhase_power (z : Circle) : (fourthPhase z).val^4 = z.val :=
  (fourth_choice z).choose_spec.1

theorem Ok.sqrtPhase (s : Selects F) (h : Ok F z) :
    Ok F (fun d => SignTable.sqrtPhase (z d)) :=
  (root_test 2 h).from_least Key.phase s phaseKey_injective fun d => (square_choice (z d)).choose_spec

theorem Ok.fourthPhase (s : Selects F) (h : Ok F z) :
    Ok F (fun d => SignTable.fourthPhase (z d)) :=
  (root_test 4 h).from_least Key.phase s phaseKey_injective fun d => (fourth_choice (z d)).choose_spec

end SU8.SignTable
