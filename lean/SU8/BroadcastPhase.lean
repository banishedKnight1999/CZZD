import SU8.ProgramFields
import SU8.Outside

/-! Restore all four determinant phases. The common square
root is computed with the same branch as the other angle extractions. -/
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
def mu (d : Samples) := sqrtPhase (Reconstruct.times (u0 d) (u1 d))
def outputPhase (d : Samples) := Reconstruct.times (u0 d) (Reconstruct.flip (mu d))
def inputPhase (d : Samples) := Reconstruct.times (mu d) (v0 d)

theorem mu_cost : Ok live mu :=
  Ok.sqrtPhase (selectable problem8) (u0_cost.timesC u1_cost)
theorem outputPhase_cost : Ok live outputPhase := u0_cost.timesC mu_cost.flipC
theorem inputPhase_cost : Ok live inputPhase := mu_cost.timesC v0_cost

theorem phases_ok (d : Samples) :
    (u0 d).val * conj (mu d).val = (outputPhase d).val ∧
    (u1 d).val * conj (mu d).val = conj (outputPhase d).val ∧
    (mu d).val * (v0 d).val = (inputPhase d).val ∧
    (mu d).val * (v1 d).val = conj (inputPhase d).val := by
  have hm : (mu d).val * (mu d).val = (u0 d).val * (u1 d).val := sqrtPhase_square _
  have p : (u0 d).val * conj (mu d).val * ((u1 d).val * conj (mu d).val) = 1 := by
    calc
      _ = ((u0 d).val*(u1 d).val)*(conj (mu d).val*conj (mu d).val) := by ring
      _ = 1 := by rw [← hm,mul_mul_mul_comm,mul_comm (mu d).val (conj (mu d).val),
        conj_unit,one_mul]
  have q : (mu d).val * (v0 d).val * ((mu d).val * (v1 d).val) = 1 := by
    rw [mul_mul_mul_comm,hm,product_one]
  have k (x : Circle) (y : ℂ) (e : x.val * y = 1) : y=conj x.val := by
    rw [← one_mul y,← conj_unit x,mul_assoc,e,mul_one]
  exact ⟨rfl,k _ _ p,rfl,k _ _ q⟩

end SU8.Emission
