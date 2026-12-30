import SU8.BellMetric

/-! The three phase increments have frequencies one, two
and four. Each of the four signed eigenphases moves by at most
seven times the chord length. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
open SU8.Encoding
theorem conj_dist (x y : ℂ) : ‖conj x - conj y‖ = ‖x-y‖ := by
  rw [← map_sub,Complex.norm_conj]

def mismatch (z w : Triple) (j : Fin 3) := ‖(z j).val - (w j).val‖

theorem phase_change (z w : Triple) (i : Fin 4) :
    ‖display z i - display w i‖ ≤ mismatch z w 0 + mismatch z w 1 + mismatch z w 2 := by
  unfold mismatch
  have a : ∀ j, ‖(z j).val‖ = 1 := fun j => (z j).property
  have b : ∀ j, ‖(w j).val‖ = 1 := fun j => (w j).property
  fin_cases i <;> simp only [display,signs,Matrix.cons_val_zero,Matrix.cons_val_one,
    quad2,quad3] <;>
    refine (triple_dist (by simp [a]) (by simp [a]) (by simp [b]) (by simp [b])).trans ?_ <;>
    simp only [conj_dist,le_refl]

theorem step_move (z : Triple) (u : Circle) (j : Fin 3) :
    mismatch (advanceTriple z u) z j ≤ (frequency j:ℝ)*‖u.val-1‖ := by
  change ‖(z j).val * u.val^frequency j - (z j).val‖ ≤ _
  rw [← mul_sub_one,norm_mul,(z j).property,one_mul]
  exact power_dist _ _

theorem coupling_move (z : Triple) (u : Circle) :
    Encoding.F (coupling (advanceTriple z u) - coupling z) ≤ 14*‖u.val-1‖ := by
  have f (w : Triple) : coupling w = toPair (diagonal (display w)) :=
    (central_exact _ _ _).symm
  rw [f,f,magic_diff,show 14*‖u.val-1‖=2*(7*‖u.val-1‖) by ring]
  apply phase_norm _ _ (by positivity)
  intro i
  apply (phase_change _ _ i).trans
  exact (add_le_add (add_le_add (step_move z u 0) (step_move z u 1))
    (step_move z u 2)).trans_eq (by norm_num [frequency];ring)

theorem shifted_distance (s : Scale δ) (z : Triple) :
    Encoding.F (coupling (shifted δ s z)-coupling z) < 14 * (31*δ/8) :=
  (coupling_move z (step δ (choice δ s z))).trans_lt
    (mul_lt_mul_of_pos_left (step_chord s _) (by norm_num))

end SU8.RegularShift
