import SU8.Reply
import SU8.MatrixInput

/-! Only the integer grid reaches the search stage. Its bit width depends on the
precision alone. -/
open SU8.Reply SU8.Net Matrix
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p L : ℕ} {R : Input} {U : Proxy.M 7}
open SU8.Budget SU8.Encoding

theorem input_limit (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) (hu : Uᴴ*U = 1)
    (j k : Fin 8) : ‖asMatrix R j k‖ ≤ 2 := by
  have t := l2_opNorm_conjTranspose_mul_self U
  rw [hu,norm_one] at t
  have a : ‖U‖ = 1 := by nlinarith [norm_nonneg U]
  have b : (1:ℝ)/2^(p+37) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  apply (Proxy.op_entry _ _ _).trans
  calc
    _ = ‖(asMatrix R-U)+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖asMatrix R-U‖+‖U‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

theorem saved_scalar (p : ℕ) (a : ℚ) (h : |(a:ℝ)| ≤ 2) :
    |PaperInput.read p a| < (2:ℤ)^(p+46) := by
  let c := grid p * (a:ℝ)
  have u : 1 ≤ grid p := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have t : |c| ≤ grid p * 2 := by
    unfold c
    rw [abs_mul,abs_of_pos (grid_pos p)]
    exact mul_le_mul_of_nonneg_left h (grid_pos p).le
  have b : (2:ℝ)^(p+46) = grid p * 4 := by
    rw [show p+46=p+44+2 by omega,pow_add,grid]
    norm_num
  have g := abs_sub_abs_le_abs_sub (evenRound c:ℝ) c
  have e : |(evenRound c:ℝ)| < (2:ℝ)^(p+46) := by linarith [even_error c]
  rw [PaperInput.read_eq]
  exact_mod_cast e

def savedAt (p : ℕ) (R : Input) (j k : Fin 8) (b : Bool) : ℤ :=
  if b then (saved p R j k).im else (saved p R j k).re

theorem saved_limit (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) (hu : Uᴴ*U = 1)
    (j k : Fin 8) (b : Bool) : |savedAt p R j k b| < (2:ℤ)^(p+46) := by
  have t := input_limit h hu j k
  cases b
  · exact saved_scalar _ _ ((Complex.abs_re_le_norm _).trans t)
  · exact saved_scalar _ _ ((Complex.abs_im_le_norm _).trans t)

end SU8.Circuit
