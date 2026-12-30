import SU8.LinearPhase
import SU8.SectorPhase

/-! Solve the unused first-layer angle to match sector traces.
The same linear rule then makes the relative rotation traceless. -/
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
def tracePhase (X : Single) := double (X 0 0).re (-(X 0 0).im)
def sandwichZ (z : Circle) (X : Single) := rotZ z * X * rotZ z

variable {X Y : Single}

theorem zero_trace (h : X 1 1 = conj (X 0 0)) :
    trace (sandwichZ (tracePhase X) X) = 0 := by
  let z := tracePhase X
  have p : (X 0 0).re * (z.val*z.val).re + (-(X 0 0).im) * (z.val*z.val).im = 0 :=
    double_zero _ _
  rw [sandwichZ,tr2]
  simp only [rotZ,diagonal_mul,mul_diagonal,h]
  calc
    _ = z.val * z.val * X 0 0 + conj (z.val * z.val * X 0 0) := by
      simp [z,pick,Complex.star_def];ring
    _ = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re,Complex.conj_re,Complex.zero_re]
        rw [Complex.mul_re]
        linear_combination 2*p
      simp only [Complex.add_im,Complex.conj_im,add_neg_cancel,Complex.zero_im]

theorem equal_trace (u : X ∈ SU B) (v : Y ∈ SU B) :
    trace (sandwichZ (tracePhase (X-Y)) X) = trace (sandwichZ (tracePhase (X-Y)) Y) := by
  have t := zero_trace (X:=X-Y) (by rw [Matrix.sub_apply,Matrix.sub_apply,diag_bar u,diag_bar v,map_sub])
  rw [sandwichZ,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_eq_zero] at t
  exact t

theorem sandwich_special (u : X ∈ SU B) (z : Circle) : sandwichZ z X ∈ SU B :=
  Sectors.su_mul (Sectors.su_mul (zu z) u) (zu z)

theorem tracePhase_cost {T : Samples → Single} (h : Ok live T) :
    Ok live (fun d => tracePhase (T d)) :=
  double_cost (h.cell 0 0).re (h.cell 0 0).im.neg

theorem sandwich_cost {z : D₀ → Circle} {T : D₀ → Single} (a : Ok F z) (b : Ok F T) :
    Ok F (fun d => sandwichZ (z d) (T d)) := (a.rotZ.mul b).mul a.rotZ

end SU8.GateRun
