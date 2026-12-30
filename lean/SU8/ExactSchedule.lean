import SU8.InstalledCosts
import SU8.TransferError

/-! Deterministic gate schedule for the corrected unitary. Its
construction depends only on the input bits and the requested precision. -/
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
open SU8.OutputBoundary (rL tL rL_cost tL_cost)
open SU8.ThirdLayer (rR rR_cost)
open SU8.AdjustInput (tR tR_cost)

def rawProgram (d : Samples) :=
  writeCenter (stitched (ends d)) (rL d) (rR d) (tL d) (tR d) (centerP d) (centerQ d)
def parameters (d : Samples) := Reconstruct.normalize (rawProgram d)

theorem rawProgram_cost : Computed rawProgram :=
  install_cost stitched_cost
    (lead_cost rL_cost rR_cost centerP_cost) (inner_cost rL_cost rR_cost centerP_cost)
    (trail_cost rL_cost rR_cost centerP_cost) (lead_cost tL_cost tR_cost centerQ_cost)
    (inner_cost tL_cost tR_cost centerQ_cost) (trail_cost tL_cost tR_cost centerQ_cost)

theorem parameters_cost : Computed parameters := normalize_cost rawProgram_cost

theorem parameters_exact (d : Samples) : decode (parameters d) = revisedGate d :=
  whole (prepared (ends d)) (centerP d) (centerQ d)

theorem parameters_bound (d : Samples) :
    Encoding.F ((decode (parameters d)).submatrix PhysicalAudit.index.symm PhysicalAudit.index.symm -
      target d) < Budget.eta (digits d) / 65536 := by
  rw [parameters_exact]
  exact gate_bound d

end SU8.Emission
