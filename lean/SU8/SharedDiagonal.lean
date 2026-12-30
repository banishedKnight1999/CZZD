import SU8.ComputedOmega
import SU8.DiagonalAngle
import SU8.BalanceCosts

/-! The common diagonal cancels in the relative input. Keep
it on each individual branch for the spin-transpose test. -/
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
def nu (d : Samples) := SharedGate.angle (SharedGate.omega d)
def sharedZ (d : Samples) := zz2 (nu d)
def sharedOutput (d : Samples) := SharedGate.center (SharedGate.omega d)

def branchP (d : Samples) := (sharedZ d)ᴴ * newQ2 d
def branchM (d : Samples) := (sharedZ d)ᴴ * lastInput d

theorem sharedZ_ok (d : Samples) : sharedZ d ∈ SU P := LeftBorder.zzSU _

theorem sharedOutput_ok (d : Samples) :
    sharedOutput d ∈ SU P ∧ sharedOutput d = RightLayers.dual (sharedOutput d) ∧
    (sharedOutput d).trace.re=0 :=
  ⟨SharedGate.center_unit (SharedGate.omega_unit d),
    SharedGate.angle_symmetric (SharedGate.omega_sym d),SharedGate.angle_trace _⟩

theorem branchP_ok (d : Samples) : branchP d ∈ SU P :=
  Sectors.su_mul (adj (sharedZ_ok d)) (newQ2_unit d)
theorem branchM_ok (d : Samples) : branchM d ∈ SU P :=
  Sectors.su_mul (adj (sharedZ_ok d)) (lastInput_ok d)

theorem branch_pair (d : Samples) : (branchP d)ᴴ * branchM d = relative d := by
  rw [branchP,branchM,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (sharedZ d),(uu (sharedZ_ok d)).right,Matrix.one_mul]
  rfl

theorem nu_cost : Ok live nu := SharedGate.angle_cost SharedGate.omega_cost
theorem sharedZ_cost : Ok live sharedZ := zz_cost nu_cost
theorem sharedOutput_cost : Ok live sharedOutput :=
  (sharedZ_cost.mul SharedGate.omega_cost).mul sharedZ_cost

theorem branchP_cost : Ok live branchP := sharedZ_cost.adj.mul newQ2_cost
theorem branchM_cost : Ok live branchM := sharedZ_cost.adj.mul lastInput_cost

end SU8.GateRun
