import SU8.SecondGate

/-! Circuit bounds for the two explicit input layers, their
relative rotation and the unreduced branches. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
theorem fields_cost : Ok live (fun d => (initial d).fields) := initial_cost
theorem firstInput_cost : Ok live firstInput := fields_cost.fst
theorem testMatrix_cost : Ok live testMatrix := by
  have a := outer_cost firstInput_cost fields_cost.snd.fst branchM_cost
  exact a.mul (dual_cost a)

theorem change_cost : Ok live change :=
  intertwiner_cost fields_cost.snd.snd.snd.fst fields_cost.snd.snd.snd.snd testMatrix_cost

theorem splitAngle_cost : Ok live (fun d => splitAngle (change d)) :=
  Ok.sqrtPhase (selectable problem8) (phase_cost change_cost)

theorem rotationBasis_cost : Ok live (fun d => axes (change d) 0) :=
  axes_cost change_cost (Ok.zero live Single)

theorem residualGate_cost :
    Ok live (fun d => residualGate (change d) (initial d).y) :=
  splitAngle_cost.rotZ.cov (rotationBasis_cost.cov fields_cost.snd.snd.snd.snd)

theorem rotInput_cost : Ok live rotInput :=
  sandwich_cost (tracePhase_cost residualGate_cost) residualGate_cost

theorem secondInput_cost : Ok live secondInput :=
  layer_cost rotationBasis_cost.adj fields_cost.snd.fst.adj (tracePhase_cost residualGate_cost)
    (Ok.sqrtPhase (selectable problem8) fields_cost.snd.snd.fst.flipC) splitAngle_cost

theorem remainP_cost : Ok live remainP :=
  branchP_cost.mul ((pos_cost secondInput_cost).mul (pos_cost firstInput_cost)).adj

theorem remainM_cost : Ok live remainM :=
  branchM_cost.mul ((neg_cost secondInput_cost).mul (neg_cost firstInput_cost)).adj

end SU8.GateRun
