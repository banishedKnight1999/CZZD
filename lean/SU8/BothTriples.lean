import SU8.FirstThree
import SU8.EmitLastCosts

/-! The two emitted triples share the diagonal phase and
the two azimuths. Their input is the corrected, exactly unitary gate. -/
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
open SU8.OutputBoundary (EL xiL rL tL zL)
open SU8.GateRun (nu)
open SU8.AdjustInput (etaR tR)
open SU8.ThirdLayer (ER rR zR)

def beforeCenter (d : Samples) := leftTable d (outputPhase d)
def centerScale (d : Samples) := broadcast (mu d) (nu d)

theorem beforeCenter_cost : Computed beforeCenter := leftTable_cost outputPhase_cost

theorem output_equation (d : Samples) :
    leftChunk (beforeCenter d) * back (localPair (leftX d) (leftY d)) * front (rotZ imaginary) =
      front (frame (rotY (finalY d))) *
      ctrl (pairGate (A0 d) * diagonal (centerScale d) * (EL d)ᴴ)
        (pairGate (A1 d) * diagonal (centerScale d) * (EL d)ᴴ) := by
  obtain ⟨a,b,_,_⟩ := phases_ok d
  rw [beforeCenter,leftTable_exact,Matrix.mul_assoc,(z_ctrl _ _ _).1,
    (Q0_ok d).2,(Q1_ok d).2,pair_scale,pair_scale,centerScale,left_phase,left_phase,a,b]
  rfl

theorem input_equation (d : Samples) :
    front (rotZ quarter) * back (localPair (rightX d) (rightY d)) * rightChunk (rightTable d) =
      ctrl ((ER d)ᴴ * (diagonal (centerScale d))ᴴ * revisedBlock d)
        ((ER d)ᴴ * (diagonal (centerScale d))ᴴ * pairGate (B1 d)) * front (frame (initial d)) := by
  obtain ⟨_,_,a,b⟩ := phases_ok d
  rw [rightTable_exact,(z_ctrl _ _ _).2,(Q3_ok d).2,pair_scale,revisedBlock,centerScale,
    right_phase,right_phase,a,b]
  simp only [GateRun.branchP,GateRun.branchM,GateRun.sharedZ,GateRun.lastInput,Matrix.mul_assoc]

def ends (d : Samples) :
    Boundaries (frame (rotY (finalY d))) (frame (initial d))
      (pairGate (A0 d)) (pairGate (A1 d)) (revisedBlock d) (pairGate (B1 d)) :=
  ⟨beforeCenter d,rightTable d,centerScale d,broadcast_unit _ _,xiL d,etaR d,rL d,rR d,tL d,tR d,
    zL d,zR d,leftX d,leftY d,rightX d,rightY d,output_equation d,input_equation d⟩

end SU8.Emission
