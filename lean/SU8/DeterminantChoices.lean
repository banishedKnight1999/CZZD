import SU8.ComputedReduction
import SU8.PhaseRoots
import SU8.Outside

/-! Remove all four determinant phases while retaining the
shared phase that the two exterior words must use. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Fiber SU8.CenterBridge SU8.Word SU8.Reconstruct SU8.Marker SU8.ExteriorPhase
open scoped Kronecker

def phaseOf (A : M4) (h : Un A) : Circle := fourthPhase ⟨A.det,unit_det h⟩

theorem phaseOf_power {A : M4} (h : Un A) : (phaseOf A h).val^4 = A.det :=
  fourthPhase_power _

theorem phaseOf_cost {A : Samples → M4} (h : Ok live A) (u : ∀ d, Un (A d)) :
    Ok live (fun d => phaseOf (A d) (u d)) :=
  Ok.fourthPhase (selectable problem8) (Ok.subtype h.det)

def u0 (d : Samples) := phaseOf (A0 d) (A0_spectrum d).1
def u1 (d : Samples) := phaseOf (A1 d) (A1_unit d)
def v0 (d : Samples) := phaseOf (B0 d) (back_ok d).1
def v1 (d : Samples) :=
  Reconstruct.flip (Reconstruct.times (Reconstruct.times (u0 d) (u1 d)) (v0 d))

theorem u0_cost : Ok live u0 := phaseOf_cost A0_cost _
theorem u1_cost : Ok live u1 := phaseOf_cost A1_cost _
theorem v0_cost : Ok live v0 := phaseOf_cost B0_cost _
theorem v1_cost : Ok live v1 := ((u0_cost.timesC u1_cost).timesC v0_cost).flipC

theorem product_one (d : Samples) :
    (u0 d).val * (u1 d).val * ((v0 d).val * (v1 d).val) = 1 := by
  rw [← mul_assoc,mul_comm]
  exact conj_unit (Reconstruct.times (Reconstruct.times (u0 d) (u1 d)) (v0 d))

theorem v1_power (d : Samples) : (v1 d).val^4 = (B1 d).det := by
  have e := congrArg (fun z : ℂ => z^4) (product_one d)
  simp only [mul_pow,u0,u1,v0,phaseOf_power,one_pow] at e
  have h := determinant_product d
  rw [← mul_assoc] at e h
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (e.trans h.symm)

def commonPhase (d : Samples) := sqrtPhase (Reconstruct.times (u0 d) (u1 d))
def outPhase (d : Samples) := Reconstruct.times (u0 d) (Reconstruct.flip (commonPhase d))
def inPhase (d : Samples) := Reconstruct.times (commonPhase d) (v0 d)

theorem common_cost : Ok live commonPhase :=
  Ok.sqrtPhase (selectable problem8) (u0_cost.timesC u1_cost)

theorem out_cost : Ok live outPhase := u0_cost.timesC common_cost.flipC
theorem in_cost : Ok live inPhase := common_cost.timesC v0_cost

theorem matched (d : Samples) :
    (u1 d).val * conj (commonPhase d).val = conj (outPhase d).val ∧
      (commonPhase d).val * (v1 d).val = conj (inPhase d).val := by
  have h : (commonPhase d).val * (commonPhase d).val = (u0 d).val * (u1 d).val :=
    sqrtPhase_square _
  have k (x : Circle) (y : ℂ) (e : x.val*y=1) : y=conj x.val := by
    rw [← one_mul y,← conj_unit x,mul_assoc,e,mul_one]
  constructor <;> apply k
  · change (u0 d).val * conj (commonPhase d).val * _ = _
    rw [mul_mul_mul_comm,← h,mul_mul_mul_comm,mul_comm _ (conj _),conj_unit,one_mul]
  change (commonPhase d).val * (v0 d).val * _ = _
  rw [mul_mul_mul_comm,h,product_one]

end SU8.CompilerRun
