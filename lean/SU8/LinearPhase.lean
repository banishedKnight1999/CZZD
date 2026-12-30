import SU8.GramPhase

/-! Solve a real linear equation on a phase or on its square.
Normalize (-B,A) first, then take a square root where required.
A free phase is set to one. -/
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
def normal (a b : ℝ) := argument (-(b:ℂ) + (a:ℂ)*Complex.I)
def linear (a b : ℝ) := normal a b
def double (a b : ℝ) := if a=0 ∧ b=0 then oneC else sqrtPhase (normal a b)

theorem normal_zero (a b : ℝ) :
    a*(normal a b).val.re+b*(normal a b).val.im = 0 := by
  let z : ℂ := -(b:ℂ) + (a:ℂ)*Complex.I
  by_cases h : z = 0
  · have e := congrArg Complex.re h
    have f := congrArg Complex.im h
    simp [z] at e f
    simp [e,f]
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr h)
  have k : (normal a b).val * (‖z‖:ℂ) = z := recover_argument z
  have e := congrArg Complex.re k
  have f := congrArg Complex.im k
  simp [z] at e f
  simp only [z]
  linear_combination a*e+b*f

theorem linear_zero (a b : ℝ) :
    a*(linear a b).val.re + b*(linear a b).val.im = 0 := normal_zero a b

theorem double_zero (a b : ℝ) :
    let z := (double a b).val * (double a b).val
    a*z.re+b*z.im=0 := by
  by_cases h : a=0 ∧ b=0
  · simp [h.1,h.2]
  dsimp only
  rw [double,if_neg h,sqrtPhase_square]
  exact normal_zero a b

variable {a b : Samples → ℝ}

theorem normal_cost (p : Reg live a) (q : Reg live b) :
    Ok live (fun d => normal (a d) (b d)) := (q.cx.neg.add (p.cx.mul (Ok.I live))).argument

theorem linear_cost (p : Reg live a) (q : Reg live b) :
    Ok live (fun d => linear (a d) (b d)) := normal_cost p q

theorem double_cost (p : Reg live a) (q : Reg live b) :
    Ok live (fun d => double (a d) (b d)) := by
  have h := normal_cost p q
  exact Ok.branch ((p.eq (Reg.zero live)).and (q.eq (Reg.zero live))) (Ok.oneC live)
    (Ok.sqrtPhase (selectable problem8) h)

end SU8.GateRun
