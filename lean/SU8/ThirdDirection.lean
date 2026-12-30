import SU8.OutputPair
import SU8.RightCommon

/-! Select the first unit vector perpendicular to both the
residual direction and the normal of the prescribed meridian. -/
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
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
def nR (d : Samples) := OutputBoundary.normal (vec (axisD d)) (OutputBoundary.pole (xiL d))
def Hn (d : Samples) := mat (nR d)
def rR (d : Samples) := pitch (xiL d) (Hn d)
def localFrame (d : Samples) := freeBasis (axisD d)

theorem nR_unit (d : Samples) : nR d ⬝ᵥ nR d=1 :=
  (OutputBoundary.normal_ok _ _).2

theorem Hn_axis (d : Samples) : Axis (Hn d) := unit_mat (nR_unit d)

theorem rR_eq (d : Samples) :
    Hn d = basis (xiL d) (rR d) * pauliZ * (basis (xiL d) (rR d))ᴴ :=
  OutputBoundary.at_pole (nR_unit d) (OutputBoundary.normal_ok _ _).1.2

theorem Hn_dot (d : Samples) : trace (Hn d * axisD d)=0 := by
  have h : vec (axisD d) ⬝ᵥ nR d = 0 := (OutputBoundary.normal_ok _ _).1.1
  have a := (transport_ok d).2.1
  rw [Hn,← vec_eq a.1,PauliVector.trace_mul,dotProduct_comm,h,Complex.ofReal_zero,mul_zero]

theorem localFrame_z (d : Samples) :
    axisD d = localFrame d * pauliZ * (localFrame d)ᴴ :=
  let a := (transport_ok d).2.1
  free_eq a.1.1 (axis_un a) a.1.2

theorem localFrame_unit (d : Samples) : Un (localFrame d) := un_of_su (free_su _)

theorem nR_cost : Ok live nR :=
  OutputBoundary.normal_cost (vec_cost axisD_cost) (OutputBoundary.pole_cost xiL_cost)
theorem Hn_cost : Ok live Hn := mat_cost nR_cost
theorem rR_cost : Ok live rR := pitch_cost xiL_cost Hn_cost
theorem localFrame_cost : Ok live localFrame := free_cost axisD_cost

end SU8.ThirdLayer
