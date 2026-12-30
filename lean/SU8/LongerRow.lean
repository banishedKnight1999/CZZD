import SU8.ExactSchedule

/-! Choose the longer row of the rank-one output matrix,
using the first row on a tie. Its sign fixes both circle representatives. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
def rowScale (x : Circle) : ℝ :=
  if x.val.im ^ 2 ≤ x.val.re ^ 2 then x.val.re else x.val.im

def swapSign (x : Circle) : Circle := ⟨-x.val,by rw [norm_neg,x.property]⟩
def fromRow (x y : Circle) := if rowScale x < 0 then swapSign y else y

theorem rowScale_sq (x : Circle) : 1/2 ≤ rowScale x ^ 2 := by
  have h := Complex.sq_norm x.val
  rw [x.property,one_pow,Complex.normSq_apply] at h
  unfold rowScale
  split <;> nlinarith

theorem long_normal (x y : Circle) :
    (fromRow x y).val * (|rowScale x| : ℝ) = (rowScale x : ℂ) * y.val := by
  unfold fromRow;split
  next h => rw [abs_of_neg h];simp [swapSign,mul_comm]
  next h => rw [abs_of_nonneg (le_of_not_gt h),mul_comm]

theorem second_circle (x y : Circle) :
    let a := (fromRow x y).val.re
    let b := (fromRow x y).val.im
    (fromRow x x).val.re = x.val.re * y.val.re * a + x.val.re * y.val.im * b ∧
    (fromRow x x).val.im = x.val.im * y.val.re * a + x.val.im * y.val.im * b := by
  have h := Complex.sq_norm y.val
  rw [y.property,one_pow,Complex.normSq_apply] at h
  by_cases g : rowScale x < 0
  · simp only [fromRow,if_pos g,swapSign,Complex.neg_re,Complex.neg_im]
    constructor
    · linear_combination -x.val.re * h
    linear_combination -x.val.im * h
  simp only [fromRow,if_neg g]
  constructor
  · linear_combination x.val.re * h
  linear_combination x.val.im * h

theorem unchanged (x y : Circle) :
    advance (rotY (fromRow x x)) (fromRow x y) = advance (rotY x) y := by
  apply Subtype.ext
  by_cases h : rowScale x < 0 <;> simp [advance,fromRow,rotY,h,swapSign]

theorem row_compensation (x y : Circle) :
    fromRow x (Reconstruct.times y quarter) = Reconstruct.times (fromRow x y) quarter := by
  apply Subtype.ext
  by_cases h : rowScale x < 0 <;> simp [fromRow,h,Reconstruct.times,swapSign]

end SU8.Emission
