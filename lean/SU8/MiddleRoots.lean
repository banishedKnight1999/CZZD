import SU8.CSDPullback
import SU8.PhaseCoordinates

/-! Closed first-quadrant square roots of the first two
central phases, evaluated by two real square roots per phase. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

open SU8.Reconstruct SU8.Word SU8.CenterBridge

def firstQuadrant (x : ℝ) : ℂ := (cosPart x : ℂ) + (sinPart x:ℂ) * Complex.I

theorem first_half {x : ℝ} (a : 0 ≤ x) (b : x ≤ Real.pi/2) :
    firstQuadrant (Real.cos x) = cis (x/2) := by
  have hx : Real.cos x = 2*(Real.cos (x/2))^2-1 := by
    simpa only [mul_div_cancel₀ x (show (2:ℝ) ≠ 0 by norm_num)] using Real.cos_two_mul (x/2)
  have c : cosPart (Real.cos x) = Real.cos (x/2) := by
    rw [cosPart,hx,show (1 + (2*Real.cos (x/2)^2-1))/2 =
      Real.cos (x/2)^2 by ring,Real.sqrt_sq]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have s : sinPart (Real.cos x) = Real.sin (x/2) := by
    rw [sinPart,hx,show (1 - (2*Real.cos (x/2)^2-1))/2 =
      Real.sin (x/2)^2 by linarith [Real.cos_sq_add_sin_sq (x/2)],Real.sqrt_sq]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [firstQuadrant,c,s];rfl

theorem square_half (x : ℝ) : cis (x/2) * cis (x/2) = cis x := by
  conv => rhs; rw [show x = x/2+x/2 by ring]
  rw [cis,cis,Real.cos_add,Real.sin_add]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub]
  linear_combination (Real.sin (x/2):ℂ)^2 * Complex.I_sq

def centralRoot (d : Samples) (i : I4) : Circle :=
  ⟨firstQuadrant (cosPart (values d i)),by
    obtain ⟨r⟩ := reference d
    have h := angle_bound r.u i
    rw [r.values,half_cos,first_half h.1 h.2,norm_cis]⟩

theorem Reference.half {d : Samples} (r : Reference d) (i : I4) :
    (centralRoot d i).val * (centralRoot d i).val = cis (Ang r.u i) := by
  have h := angle_bound r.u i
  simp only [centralRoot,r.values,half_cos,first_half h.1 h.2,square_half]

theorem quadrant_cost {x : Samples → ℝ} (h : Reg live x) :
    Ok live (fun d => firstQuadrant (x d)) :=
  (live_sqrt (((Reg.one live).add h).div (Reg.two live))).cx.add
    ((live_sqrt (((Reg.one live).sub h).div (Reg.two live))).cx.mul (Ok.I live))

theorem central_root_cost (i : I4) : Ok live (fun d => centralRoot d i) :=
  Ok.subtype (quadrant_cost (live_sqrt (((Reg.one live).add (values_cost.entry i).real).div
    (Reg.two live))))

theorem quarter_cost : Ok live (fun _ => quarter) :=
  Ok.subtype (let a := ((live_sqrt (Reg.two live)).div (Reg.two live)).cx
              a.add (a.mul (Ok.I live)))

end SU8.CompilerRun
