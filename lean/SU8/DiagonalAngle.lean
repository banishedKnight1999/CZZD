import SU8.MarkerCosts

/-! The simultaneous diagonal uses the signed normalized pair
from the trace equation. Compute the angle once for both outer circuits. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
open SU8.LeftBorder

def angle (K : Pair) := double K.trace.re (-((pauliZ ⊗ₖ pauliZ) * K).trace.im)
def center (K : Pair) := zz2 (angle K) * K * zz2 (angle K)

theorem angle_trace (K : Pair) : (center K).trace.re = 0 := by
  let z := angle K
  have a : K.trace.re*(z.val*z.val).re + (-((pauliZ ⊗ₖ pauliZ) * K).trace.im)*
      (z.val*z.val).im=0 := double_zero _ _
  have e : z.val*z.val = (Reconstruct.times z z).val := rfl
  rw [center,trace_mul_cycle,zz_square e,zz_spin,interaction,add_mul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,trace_smul]
  simp [Reconstruct.times]
  simp at a
  linarith

theorem angle_symmetric {K : Pair} (h : K = RightLayers.dual K) :
    center K = RightLayers.dual (center K) := by
  have b : RightLayers.dual K = K := h.symm
  rw [center,dual_mul,dual_mul,dual_zz,b,Matrix.mul_assoc]

theorem center_unit {K : Pair} (u : K ∈ SU P) : center K ∈ SU P :=
  Sectors.su_mul (Sectors.su_mul (zzSU _) u) (zzSU _)

theorem angle_cost {T : Samples → Pair} (a : Ok live T) : Ok live (fun d => angle (T d)) :=
  double_cost a.trace.re ((((Ok.pauliZ live).kron (Ok.pauliZ live)).mul a).trace.im.neg)

end SU8.SharedGate
