import SU8.ComputedCartan

/-! The sixteen rational unit-circle points. Chord lengths
provide direct bounds without evaluating inverse trigonometric functions. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
def Scale (δ : ℝ) := 0 < δ ∧ δ ≤ 1/2048
def parameter (δ : ℝ) (i : Fin 16) := δ * (1 + (i.val:ℝ)/16)

def rationalPoint (t : ℝ) : Circle :=
  ⟨Complex.mk ((1-t^2)/(1+t^2)) ((2*t)/(1+t^2)),by
    have h : 0 < 1+t^2 := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,one_pow,
      Complex.normSq_apply]
    change (1-t^2)/(1+t^2) * ((1-t^2)/(1+t^2)) + (2*t)/(1+t^2) * ((2*t)/(1+t^2)) = 1
    field_simp
    ring⟩

def step (δ : ℝ) (i : Fin 16) := rationalPoint (parameter δ i)

theorem point_formula (t : ℝ) :
    (rationalPoint t).val = (1+Complex.I*(t:ℂ))^2 / ((1+t^2:ℝ):ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (by positivity : (1+t^2:ℝ) ≠ 0))]
  have h : 0 < 1+t^2 := by positivity
  rw [pow_two (1+Complex.I*(t:ℂ))]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,
      Complex.one_im,rationalPoint] <;>
    field_simp <;> ring

theorem parameter_bounds (s : Scale δ) (i : Fin 16) :
    0 < parameter δ i ∧ parameter δ i ≤ 31*δ/16 ∧ parameter δ i ≤ 1/4 := by
  have h : (i.val:ℝ) ≤ 15 := by exact_mod_cast (show i.val ≤ 15 by omega)
  have p := s.1
  have k : parameter δ i ≤ 31*δ/16 := by
    unfold parameter
    nlinarith
  exact ⟨by unfold parameter;positivity,k,by linarith [s.2]⟩

theorem parameter_space (s : Scale δ) (e : i < j) :
    δ/16 ≤ parameter δ j - parameter δ i := by
  have a : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from e)
  unfold parameter
  nlinarith [s.1]

theorem chord {t : ℝ} (h : 0 < t) : ‖(rationalPoint t).val - 1‖ < 2*t := by
  have p : 0 < 1+t^2 := by positivity
  have k : ‖(rationalPoint t).val - 1‖^2 = 4*t^2/(1+t^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [rationalPoint]
    field_simp
    ring
  have e : 4*t^2/(1+t^2) < (2*t)^2 := by
    rw [div_lt_iff₀ p]
    nlinarith [pow_pos h 4]
  nlinarith

theorem step_chord (s : Scale δ) (i : Fin 16) :
    ‖(step δ i).val - 1‖ < 31*δ/8 := by
  have a := parameter_bounds s i
  exact (chord a.1).trans_le (by linarith [a.2.1])

end SU8.RegularShift
