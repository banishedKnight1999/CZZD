import SU8.PathProduct

/-! Pythagoras for two velocities with zero complex trace
pairing in the same reference frame. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem norm_trace (A : SquareOp ι) : F A ^ 2 = (Aᴴ * A).trace.re := by
  have h (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  rw [F_sq]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    Matrix.conjTranspose_apply,h]
  rw [Finset.sum_comm]

theorem vanish_rev {A B : SquareOp ι} (h : (Aᴴ * B).trace = 0) : (Bᴴ * A).trace = 0 := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
    (show (Aᴴ * B)ᴴ.trace = 0 by rw [trace_conjTranspose,h,star_zero])

theorem norm_add {A B : SquareOp ι} (h : (Aᴴ * B).trace = 0) :
    F (A+B) ^ 2 = F A ^ 2 + F B ^ 2 := by
  simp only [norm_trace,conjTranspose_add,Matrix.mul_add,Matrix.add_mul,trace_add,
    h,vanish_rev h,add_zero,zero_add,Complex.add_re]

theorem tensor_pairing (A C : SquareOp ι) (B D : SquareOp κ) :
    ((A ⊗ₖ B) * (C ⊗ₖ D)).trace = (A*C).trace * (B*D).trace := by
  rw [← mul_kronecker_mul,trace_kronecker]

variable [DecidableEq ι] [DecidableEq κ]

theorem tensor_sum {A : SquareOp ι} (h : A.trace=0) (B : SquareOp κ) :
    F ((A ⊗ₖ (1:SquareOp κ)) + ((1:SquareOp ι) ⊗ₖ B)) ^ 2 =
      F A ^ 2 * Fintype.card κ + Fintype.card ι * F B ^ 2 := by
  have e : (A ⊗ₖ (1:SquareOp κ))ᴴ = Aᴴ ⊗ₖ (1:SquareOp κ) := by
    rw [adj_tensor,conjTranspose_one]
  have u : Un (1:SquareOp ι) := by simp [Un]
  have v : Un (1:SquareOp κ) := by simp [Un]
  rw [norm_add,F_tensor,F_tensor,mul_pow,mul_pow,F_unit u,F_unit v,root_sq,root_sq]
  rw [e,tensor_pairing,Matrix.mul_one,trace_conjTranspose,h,star_zero,zero_mul]

end SU8.Rounding
