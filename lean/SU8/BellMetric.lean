import SU8.QuaternionClamp

/-! Frobenius distance in the Bell basis. Error estimates
use one copy of each diagonal phase. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
open SU8.Encoding SU8.Marker
theorem magic_norm (X : M4) : Encoding.F (toPair X) = Encoding.F X := by
  rw [F_trace,F_trace,toPair,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magicᴴ magic,magic_gram,Matrix.one_mul,trace_mul_comm]
  simp only [Matrix.mul_assoc,magic_gram,Matrix.mul_one]

theorem magic_diff (X Y : M4) :
    Encoding.F (toPair X - toPair Y) = Encoding.F (X-Y) := by
  rw [← magic_norm]
  simp only [toPair,Matrix.mul_sub,Matrix.sub_mul]

theorem diagonal_norm (v : Fin 4 → ℂ) :
    Encoding.F (diagonal v) ^ 2 = ∑ j, ‖v j‖^2 := by
  rw [F_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ e;simp [diagonal_apply,e.symm]
  simp

theorem phase_norm (v w : Fin 4 → ℂ) {t : ℝ} (p : 0 ≤ t)
    (h : ∀ i, ‖v i-w i‖ ≤ t) : Encoding.F (diagonal v - diagonal w) ≤ 2*t := by
  rw [diagonal_sub]
  have e : Encoding.F (diagonal (v-w))^2 ≤ (2*t)^2 := by
    rw [diagonal_norm]
    apply (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => t^2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans_eq
    simp;ring
  exact le_of_sq_le_sq e (by positivity)

theorem product_dist {x y u v : ℂ} (h : ‖x‖=1) (g : ‖v‖=1) :
    ‖x*y-u*v‖ ≤ ‖x-u‖+‖y-v‖ := by
  rw [show x*y-u*v = (x-u)*v+x*(y-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,h,g,mul_one,one_mul]

theorem triple_dist {x y z u v w : ℂ}
    (a : ‖x‖=1) (b : ‖y‖=1) (c : ‖v‖=1) (d : ‖w‖=1) :
    ‖x*y*z-u*v*w‖ ≤ ‖x-u‖+‖y-v‖+‖z-w‖ :=
  (product_dist (by rw [norm_mul,a,b,one_mul]) d).trans (add_le_add (product_dist a c) le_rfl)

end SU8.RegularShift
