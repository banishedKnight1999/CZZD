import SU8.RegularSetting

/-! Combine the two perturbations. The outer matrices other
than the first local gate are unchanged. -/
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
theorem revised_error (s : Scale δ) {v : Factors} (h : v.unit)
    {p : Setting} (a : Valid p) :
    Encoding.F (realize v (revised δ s p) - realize v p) < 249/4 * δ := by
  have ax := Sectors.un_of_su h.2.2.1
  have bx := Sectors.un_of_su h.2.1
  have cx := Sectors.un_of_su h.2.2.2
  have t : Un ((v.paᴴ * quatW p.1) ⊗ₖ v.lb) :=
    unitTensor (ax.adj.mul (Sectors.un_of_su (quatW_su a))) bx
  have u : Un (coupling (shifted δ s p.2)) := Sectors.un_of_su (central_su _ _ _)
  apply (product_error t u (unitTensor ax cx)).trans_lt
  rw [local_diff h.2.2.1 h.2.1]
  change 2*norm4 (adjusted δ p.1-p.1)+
    Encoding.F (coupling (shifted δ s p.2)-coupling p.2) < _
  linarith [adjusted_distance s a,shifted_distance s p.2]

theorem regularized_error (s : Scale δ) {v : Factors} (h : v.unit) :
    Encoding.F (realize v (regularize δ s (prepared v)) - v.value) < 249/4 * δ := by
  rw [← realize_prepared h,regularize]
  split
  · rw [sub_self,Encoding.F]
    simp only [zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
      Real.sqrt_zero]
    linarith [s.1]
  exact revised_error s h (rotor_ok h).1

/-- This leaves at most 2^(-p-16) for the change in the input branch. -/
def delta (p : ℕ) := Budget.eta p / 4194304

theorem delta_scale (p : ℕ) : Scale (delta p) := by
  have a : Budget.eta p ≤ 1 := by
    rw [Budget.eta,div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  unfold Scale delta
  constructor <;> linarith [Budget.eta_pos p]

theorem relative_error (p : ℕ) {v : Factors} (h : v.unit) :
    Encoding.F (realize v (regularize (delta p) (delta_scale p) (prepared v)) - v.value)
      < 249/16777216 * Budget.eta p := by
  exact (regularized_error (delta_scale p) h).trans_eq (by unfold delta;ring)

theorem adj_error (A B : Pair) :
    Encoding.F (Aᴴ-Bᴴ) = Encoding.F (A-B) := by
  rw [← conjTranspose_sub,F_trace,F_trace,conjTranspose_conjTranspose,trace_mul_comm]

end SU8.RegularShift
