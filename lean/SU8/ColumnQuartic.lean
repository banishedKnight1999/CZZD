import SU8.FourthForm
import SU8.RotatedBlocks

/-! A common kernel direction gives a zero of the exact quartic
resultant. This includes the input direction at infinity. -/
open Polynomial SU8.TransferK SU8.Elimination SU8.PolarPolynomial SU8.RotatedBlocks
noncomputable section
namespace SU8.FourthForm
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

variable {z t u ω : ℂ}

theorem sum_at (F : ℕ → ℕ → ℂ) (z : ℂ) :
    evalRingHom z ∘ sumForm F = Minor.sumForm F (some z) := by
  funext j
  change eval z (sumForm F j) = _
  simp only [sumForm,Minor.sumForm,eval_add,eval_mul,
    eval_C,eval_pow,eval_X]
  ring

theorem diff_at (F : ℕ → ℕ → ℂ) (z : ℂ) :
    evalRingHom z ∘ diffForm F = Minor.diffForm F (some z) := by
  funext j
  change eval z (diffForm F j) = _
  simp only [diffForm,Minor.diffForm,eval_add,eval_mul,
    eval_C,eval_pow,eval_X]
  ring

theorem vanishes {V : M 8 ℂ} (h : Chart z ω t u) (hw : ω ≠ 0)
    (w : Option ℂ) (ha : Minor.first (raw V) t w = 0)
    (hb : Minor.second (raw V) t w = 0) :
    eval z (resultant V) = 0 := by
  have ht : t ≠ 0 := left_ne_zero_of_mul_eq_one h.inv
  have e : 1+t^2 = t*ω := by rw [h.sum,mul_add,h.inv,sq,add_comm]
  have p : Minor.project t = some z := by
    have he : 1/t = u := by rw [div_eq_iff ht,mul_comm,h.inv]
    rw [Minor.project,if_neg ht,he,← h.diff]
  obtain ⟨f,g⟩ := Minor.transform (raw V) t (by rw [e];exact mul_ne_zero ht hw) w ha hb
  rw [p] at f g
  change evalRingHom z (C _ * (syl 4 4 (sumForm (raw V)) (diffForm (raw V))).det) = 0
  rw [map_mul,FixedProxy.map_syl,sum_at,diff_at,common_root (by decide) (by decide) w f g,
    mul_zero]

theorem column {V : M 8 ℂ} (h : Chart z ω t u) (hw : ω ≠ 0) {a b : ℂ}
    (hn : a ≠ 0 ∨ b ≠ 0)
    (h₁ : (Quartic.compress (blocks V) 1 t a b).det = 0)
    (h₂ : (Quartic.compress (blocks V) (-t) 1 a b).det = 0) :
    eval z (resultant V) = 0 := by
  obtain ⟨f,g⟩ := Quartic.coefficient_forms (blocks V) t a b
  rw [f] at h₁
  rw [g] at h₂
  by_cases e : a = 0
  · rw [if_pos e] at h₁ h₂
    have k := pow_ne_zero 4 (hn.resolve_left (not_not.mpr e))
    exact vanishes h hw none ((mul_eq_zero.mp h₁).resolve_left k)
      ((mul_eq_zero.mp h₂).resolve_left k)
  · rw [if_neg e] at h₁ h₂
    have k := pow_ne_zero 4 e
    exact vanishes h hw (some (b/a)) ((mul_eq_zero.mp h₁).resolve_left k)
      ((mul_eq_zero.mp h₂).resolve_left k)

end SU8.FourthForm
