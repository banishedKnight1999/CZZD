import SU8.Meridian

/-! Compute the signed meridian formula with algebraic coordinates.
These formulas need no trigonometric oracle. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FrameChoice
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open scoped Classical
variable {z : Samples → ℂ} {e : Samples → Circle} {T : Samples → Single}

theorem longitude_cost (x : Ok live z) : Ok live (fun d => longitude (z d)) :=
  Ok.branch (x.eq (Ok.zero live ℂ)) (Ok.oneC live)
    (Ok.sqrtPhase (selectable problem8) x.neg.argument)

theorem pitch_cost (a : Ok live e) (b : Ok live T) :
    Ok live (fun d => pitch (e d) (T d)) := by
  have y := (((a.val.mul a.val).conj.mul (b.cell 0 1)).re.cx.mul (Ok.I live))
  exact Ok.sqrtPhase (selectable problem8) (((b.cell 0 0).re.cx.sub y).argument)

theorem free_cost (h : Ok live T) : Ok live (fun d => freeBasis (T d)) :=
  (longitude_cost (h.cell 0 1)).basis (pitch_cost (longitude_cost (h.cell 0 1)) h)

end SU8.FrameChoice
