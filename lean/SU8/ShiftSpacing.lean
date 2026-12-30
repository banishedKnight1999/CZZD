import SU8.RationalShifts

/-! The relative phase of two distinct trials has positive
imaginary part separated from zero on the whole precision range. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
def quotient (a b : Circle) := Reconstruct.times b (Reconstruct.flip a)

theorem quotient_dist (a b : Circle) : ‖(quotient a b).val - 1‖ = ‖b.val-a.val‖ := by
  have e : (quotient a b).val-1 = (b.val-a.val)*conj a.val := by
    change b.val*conj a.val-1 = _
    rw [sub_mul,mul_comm a.val,conj_unit]
  rw [e,norm_mul,Complex.norm_conj,a.property,mul_one]

theorem quotient_im (x y : ℝ) :
    (quotient (rationalPoint x) (rationalPoint y)).val.im =
      (y-x)*(2*(1+x*y)) / ((1+x^2)*(1+y^2)) := by
  have hx : 0 < 1+x^2 := by positivity
  have hy : 0 < 1+y^2 := by positivity
  change ((rationalPoint y).val * conj (rationalPoint x).val).im = _
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,rationalPoint]
  field_simp
  ring

theorem quotient_lower {x y : ℝ} (a : 0 < x) (b : x < y) (c : y ≤ 1/4) :
    y-x ≤ (quotient (rationalPoint x) (rationalPoint y)).val.im := by
  rw [quotient_im,le_div_iff₀ (by positivity : 0 < (1+x^2)*(1+y^2))]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr b.le)
  have m : 1+x^2 ≤ 17/16 := by nlinarith
  have n : 1+y^2 ≤ 17/16 := by nlinarith
  have t := mul_le_mul m n (by positivity) (by norm_num)
  nlinarith

def ratio (δ : ℝ) (i j : Fin 16) := quotient (step δ i) (step δ j)

theorem ratio_small (s : Scale δ) (i j : Fin 16) : ‖(ratio δ i j).val-1‖ ≤ 8*δ := by
  rw [ratio,quotient_dist]
  have e := dist_triangle (step δ j).val (1:ℂ) (step δ i).val
  simp only [dist_eq_norm] at e
  have k := step_chord s i
  have v := step_chord s j
  have b := norm_sub_rev (1:ℂ) (step δ i).val
  linarith [s.1]

theorem ratio_large (s : Scale δ) (e : i < j) : δ/16 ≤ (ratio δ i j).val.im := by
  have k := parameter_space s e
  exact k.trans (quotient_lower (parameter_bounds s i).1
    (by linarith [s.1]) (parameter_bounds s j).2.2)

end SU8.RegularShift
