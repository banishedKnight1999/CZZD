import SU8.SkewComponent

/-! Compute the nonnegative cosine and the symmetric factor.
The exact zero test implements the branch with vanishing cosine. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U H : Single} {z : Circle}
variable {x : Samples → Single}

theorem gy_cost (a : Ok live x) : Reg live (fun d => gy (x d)) :=
  (a.cell 0 1).re

theorem c_cost (a : Ok live x) : Reg live (fun d => c (x d)) :=
  live_sqrt ((Reg.one live).sub ((gy_cost a).pow 2))

theorem delta_cost (a : Ok live x) : Ok live (fun d => delta (x d)) :=
  ((c_cost a).cx.add ((gy_cost a).cx.mul (Ok.I live))).argument

theorem trim_cost (a : Ok live x) : Ok live (fun d => trim (x d)) := by
  have r := c_cost a
  have t := (a.cell 0 0).re.div r
  have s := (a.cell 0 0).im.div r
  have i := (a.cell 0 1).im.div r
  exact Ok.branch (r.eq (Reg.zero live)) (Ok.one live Single)
    ((t.cx.add (s.cx.mul (Ok.I live))).spin ((Reg.zero live).cx.add (i.cx.mul (Ok.I live))))

theorem y_formula (h : U ∈ SU B) :
    y (delta U) = (c U:ℂ) • (1:Single) + ((gy U:ℂ)*Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y,frame,rotY,spin,delta_ok h,pauliY,Matrix.one_apply,
    Complex.star_def,mul_assoc]

theorem congruence (u : U ∈ SU B) (h : H ∈ SU B) (a : Hᵀ=H) (b : H*H=trim U) :
    U = H * y (delta U) * Hᵀ := by
  have g := spin_dual h
  have t := (uu h).right
  have e : H * pauliY * Hᵀ = pauliY := by
    rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,t,Matrix.one_mul]
  rw [y_formula u,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,e,a,b]
  exact Matrix.ext (trim_eq u)

end SU8.OutputSplit
