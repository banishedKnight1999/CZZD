import SU8.ThirdPlane
import SU8.RightCommon

/-! The cancellation angle is the ordered half angle of the
solution in the local frame of the residual axis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
def solve (u : Circle) (b : ℂ) (c : ℝ) := GateRun.double c (conj u.val * b).im
def readQ (u : Circle) (b : ℂ) (c : ℝ) :=
  let z := solve u b c
  ((motion u z)ᴴ * effect b c * motion u z) (1,0) (0,0)

theorem cancellation (u : Circle) (b : ℂ) (c : ℝ) :
    let z := solve u b c
    (motion u z)ᴴ * effect b c * motion u z = bare (readQ u b c) ⊗ₖ (1:Single) := by
  let z := solve u b c
  have he : c * (z.val * z.val).re + (conj u.val * b).im * (z.val * z.val).im = 0 :=
    GateRun.double_zero _ _
  have hp := congrArg Complex.re (conj_unit u)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,neg_mul,
    sub_neg_eq_add] at hp
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] at he
  unfold readQ
  change (motion u z)ᴴ * effect b c * motion u z = bare (((motion u z)ᴴ * effect b c * motion u z) (1,0) (0,0)) ⊗ₖ (1:Single)
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [motion,effect,bare,eqAxis,pauliZ,kroneckerMap_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,
      show (0:P) ≠ (0,1) by decide,
      show (0:P) ≠ (1,0) by decide,show (1:P) ≠ (0,1) by decide,
      show (1:P) ≠ (1,0) by decide,show ((0,1):P) ≠ 0 by decide,
      show ((1,0):P) ≠ 0 by decide,show ((0,1):P) ≠ 1 by decide,
      show ((1,0):P) ≠ 1 by decide] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;>
    first | ring1 | linear_combination he - c*z.val.im^2 * hp
          | linear_combination -he + c*z.val.im^2 * hp

end SU8.ThirdLayer
