import SU8.ThirdProduct

/-! All parameters of the third layer and its remaining
frames are algebraic functions of the selected branches. -/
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
theorem omega_cost : Ok live omega :=
  Ok.sqrtPhase (selectable problem8) (aCos_cost.cx.add (aSin_cost.cx.mul (Ok.I live))).argument

theorem axisLeft_cost : Ok live axisLeft := free_cost thirdAxis_cost
theorem axisRight_cost : Ok live axisRight := free_cost axisB_cost

theorem Wc_cost : Ok live Wc :=
  (((axisLeft_cost.mul omega_cost.rotZ).mul axisLeft_cost.adj).kron (Ok.one live Single)).mul
    innerM_cost

theorem N_cost : Ok live N :=
  (((axisLeft_cost.kron (Ok.one live Single)).adj).mul Wc_cost).mul
    (axisRight_cost.kron (Ok.one live Single))

theorem leftA_cost : Ok live leftA := axisLeft_cost.mul (zeta_cost N_cost).rotZ
theorem leftB_cost : Ok live leftB := basisB_cost N_cost

theorem layer3_cost : Ok live layer3 :=
  GateRun.layer_cost axisRight_cost.adj (rightB_cost N_cost) omega_cost (Ok.oneC live)
    (angleB_cost N_cost)

end SU8.ThirdLayer
