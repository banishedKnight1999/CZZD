import SU8.EmitFirstCosts
import SU8.ThirdLayerCosts
import SU8.BroadcastPhase

/-! Emit the input-side program with the phase absorbed at
time zero and attach the remaining pair of single-qubit frames. -/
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
open SU8.ThirdLayer
open SU8.AdjustInput (nextLayer nextLayer_cost)
open SU8.GateRun (firstInput firstInput_cost branchP branchM)

def rightX (d : Samples) := extract (leftA d) (leftA_ok d)
def rightY (d : Samples) := extract (leftB d) (leftB_ok d)
def rightTable (d : Samples) :=
  fillRight (firstInput d) (nextLayer d) (layer3 d) (firstFrame (inputPhase d) (initial d))

theorem rightX_cost : Ok live rightX := extract_cost leftA_cost leftA_ok
theorem rightY_cost : Ok live rightY := extract_cost leftB_cost leftB_ok
theorem rightTable_cost : Computed rightTable :=
  fillRight_cost firstInput_cost nextLayer_cost layer3_cost
    (firstFrame_cost inputPhase_cost initial_cost)

theorem rightTable_exact (d : Samples) :
    front (rotZ quarter) * back (localPair (rightX d) (rightY d)) * rightChunk (rightTable d) =
      ctrl ((ER d)ᴴ * branchP d) ((ER d)ᴴ * branchM d) *
        front (rotZ (inputPhase d)) * front (frame (initial d)) := by
  rw [threeP,threeM]
  exact rightFinish (firstInput d) (nextLayer d) (layer3 d) rfl
    (leftA_ok d) (leftB_ok d) (inputPhase d) (initial d)

end SU8.Emission
