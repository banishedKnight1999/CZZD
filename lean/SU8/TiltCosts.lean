import SU8.TiltedInput

/-! Circuit bounds for the second layer, its free angle and
the two transported axes used by the exterior layers. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.AdjustInput
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.RightPlane
variable {Q r : Single}
theorem normalAt_cost : Ok live normalAt := BellOrder.normal_cost remainM_cost remainM_ok

theorem theta_cost : Ok live theta := by
  have a := normalAt_cost.mul rotInput_cost.adj
  exact double_cost a.trace.im.neg (a.mul (Ok.pauliZ live)).trace.re.neg

theorem base_cost : Ok live base :=
  (rotInput_cost.adj.mul (theta_cost.rotZ.mul theta_cost.rotZ)).adj

theorem rawAxis_cost : Ok live rawAxis := along_cost base_cost normalAt_cost
theorem axisB_cost : Ok live axisB := theta_cost.rotZ.adj.cov rawAxis_cost
theorem aCos_cost : Reg live aCos := (base_cost.cell 0 0).re
theorem aSin_cost : Reg live aSin := (len_cost (spinVec_cost base_cost)).neg
theorem axisD_cost : Ok live axisD := BellOrder.corr_cost remainM_cost remainM_ok
theorem vectorV_cost : Ok live vectorV :=
  BellOrder.vectorAt_cost remainM_cost remainM_ok rawAxis_cost
theorem vectorW_cost : Ok live vectorW :=
  BellOrder.otherAt_cost remainM_cost remainM_ok rawAxis_cost

theorem nextLayer_cost : Ok live nextLayer := by
  have h := info_cost secondInput_cost
  have a := h.snd.snd
  exact layer_cost h.fst h.snd.fst (theta_cost.flipC.timesC a.fst) a.snd.fst a.snd.snd

theorem afterP_cost : Ok live afterP :=
  remainP_cost.mul (theta_cost.rotZ.kron (Ok.one live Single))
theorem afterM_cost : Ok live afterM :=
  remainM_cost.mul (theta_cost.rotZ.adj.kron (Ok.one live Single))

end SU8.AdjustInput
