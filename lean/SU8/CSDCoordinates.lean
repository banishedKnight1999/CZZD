import SU8.OrderedSpectrum

/-! Positive square roots give the two diagonal factors
and the inverse scaling in the formula for the second output
branch. No trigonometric evaluations are needed. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

def cosPart (x : ℝ) := Real.sqrt ((1+x)/2)
def sinPart (x : ℝ) := Real.sqrt ((1-x)/2)
def gap (x : ℝ) := Real.sqrt (1-x^2)
def centerC (d : Samples) := diagonal (tags (cosPart ∘ values d))
def centerS (d : Samples) := diagonal (tags (sinPart ∘ values d))
def inverseGap (d : Samples) := diagonal (fun i => ((gap (values d i):ℂ))⁻¹)
def A1 (d : Samples) := down d * A0 d * inverseGap d

theorem centerC_cost : Ok live centerC :=
  (tags_ok (Ok.array fun i => (live_sqrt (((Reg.one live).add (values_cost.entry i).real).div
    (Reg.two live))).ok)).diag

theorem centerS_cost : Ok live centerS :=
  (tags_ok (Ok.array fun i => (live_sqrt (((Reg.one live).sub (values_cost.entry i).real).div
    (Reg.two live))).ok)).diag

theorem inverseGap_cost : Ok live inverseGap := by
  apply Ok.diag
  apply Ok.array
  intro i
  exact (live_sqrt ((Reg.one live).sub ((values_cost.entry i).real.pow 2))).cx.cinv

theorem A1_cost : Ok live A1 := (down_cost.mul A0_cost).mul inverseGap_cost

theorem half_cos (u : Angles) (i : I4) : cosPart (eigen u i) = Real.cos (Ang u i) := by
  have b := angle_bound u i
  rw [cosPart,eigen,Real.cos_two_mul,show (1 + (2*Real.cos (Ang u i)^2-1))/2 =
    Real.cos (Ang u i)^2 by ring,Real.sqrt_sq]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],b.2⟩

theorem half_sin (u : Angles) (i : I4) : sinPart (eigen u i) = Real.sin (Ang u i) := by
  have b := angle_bound u i
  rw [sinPart,eigen,Real.cos_two_mul,show (1 - (2*Real.cos (Ang u i)^2-1))/2 =
    Real.sin (Ang u i)^2 by linarith [Real.cos_sq_add_sin_sq (Ang u i)],Real.sqrt_sq]
  exact Real.sin_nonneg_of_nonneg_of_le_pi b.1 (by linarith [Real.pi_pos])

theorem full_gap (u : Angles) (i : I4) : gap (eigen u i) = sine u i := by
  have b := angle_bound u i
  rw [gap,eigen,sine,show 1 - Real.cos (2*Ang u i)^2 =
    Real.sin (2*Ang u i)^2 by linarith [Real.cos_sq_add_sin_sq (2*Ang u i)],Real.sqrt_sq]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

variable {d : Samples}

theorem Reference.center (r : Reference d) :
    centerC d = Polar.C r.u ∧ centerS d = Polar.S r.u := by
  rw [centerC,centerS,r.values]
  constructor <;> apply congrArg (fun v : Vec => diagonal v) <;> funext i <;>
    simp only [tags,Function.comp_apply,half_cos,half_sin]

theorem Reference.gap_ne (r : Reference d) (i : I4) : tags (sine r.u) i ≠ 0 := by
  have h := down_det d
  rw [r.blocks.2,det_mul,det_mul,det_diagonal] at h
  intro e
  rw [Finset.prod_eq_zero (Finset.mem_univ i) e,mul_zero,zero_mul] at h
  exact h rfl

theorem Reference.inverse (r : Reference d) :
    diagonal (tags (sine r.u)) * inverseGap d = 1 := by
  rw [inverseGap,r.values,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg (fun v : Vec => diagonal v)
  funext i
  rw [full_gap]
  exact mul_inv_cancel₀ (r.gap_ne i)

end SU8.CompilerRun
