import SU8.PairedEuler

/-! Evaluate the two row entries, their lengths and the
exterior phases by algebraic operations. -/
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
variable {r s p : Samples → Circle}

theorem rowA_cost (a : Ok live r) (b : Ok live s) (f : Ok live p) :
    Ok live (fun d => rowA (r d) (s d) (p d)) :=
  ((a.val.re.cx.mul f.val).mul b.val.re.cx).add ((a.val.im.cx.mul f.val.conj).mul b.val.im.cx)

theorem rowB_cost (a : Ok live r) (b : Ok live s) (f : Ok live p) :
    Ok live (fun d => rowB (r d) (s d) (p d)) :=
  ((a.val.re.cx.mul f.val).mul b.val.im.cx).sub ((a.val.im.cx.mul f.val.conj).mul b.val.re.cx)

theorem lead_cost (a : Ok live r) (b : Ok live s) (f : Ok live p) :
    Ok live (fun d => lead (r d) (s d) (p d)) :=
  Ok.sqrtPhase (selectable problem8) ((rowA_cost a b f).argument.timesC (rowB_cost a b f).argument)

theorem trail_cost (a : Ok live r) (b : Ok live s) (f : Ok live p) :
    Ok live (fun d => trail (r d) (s d) (p d)) :=
  (lead_cost a b f).flipC.timesC (rowA_cost a b f).argument

theorem inner_cost (a : Ok live r) (b : Ok live s) (f : Ok live p) :
    Ok live (fun d => inner (r d) (s d) (p d)) := by
  apply Ok.subtype
  apply ((rowA_cost a b f).modulus.cx.add ((rowB_cost a b f).modulus.cx.mul (Ok.I live))).congr
  intro d;apply Complex.ext <;> simp [inner,middleAngle]

end SU8.Emission
