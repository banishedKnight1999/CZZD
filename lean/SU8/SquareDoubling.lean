import SU8.SquareIteration

/-! Every update squares the relative error bound. The floor
inside the iteration can only improve the upper estimate. -/
open SU8.Newton
namespace SU8.IntegerNewton
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {w a g k : ℕ}
theorem update_sq (a g : ℕ) :
    2*(g:ℝ)*update a g ≤ (g:ℝ)^2 + a := by
  have t : update a g * 2 ≤ g+a/g :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (min_le_right _ _)
  have h : 2*g*update a g ≤ g^2 + a := by
    nlinarith [Nat.mul_le_mul_left g t,Nat.div_mul_le_self a g]
  exact_mod_cast h

theorem update_upper {s q : ℝ} (hs : 0 < s) (hsq : (a:ℝ) = s^2) (hq : 0 < q)
    (hg : (g:ℝ) ≤ s+2*s/q) :
    (update a g:ℝ) ≤ s+2*s/q^2 := by
  by_cases t : (update a g:ℝ) ≤ s
  · exact t.trans (le_add_of_nonneg_right (by positivity))
  have m : (update a g:ℝ) ≤ g := by exact_mod_cast (show update a g ≤ g from min_le_left _ _)
  have v : s ≤ (g:ℝ) := (le_of_not_ge t).trans m
  have a₁ := update_sq a g
  rw [hsq] at a₁
  have a₂ : 2*s*((update a g:ℝ)-s) ≤ (g-s)^2 := by
    nlinarith only [a₁,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr (le_of_not_ge t))]
  have a₃ : ((g:ℝ)-s)^2 ≤ (2*s/q)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h : (2*s/q)^2 = 2*s*(2*s/q^2) := by field_simp;ring
  rw [h] at a₃
  have a₄ := le_of_mul_le_mul_left (a₂.trans a₃) (by positivity : 0 < 2*s)
  linarith only [a₄]

theorem iterate_bounds (ha : 0 < a) (hw : a < 2^w) (k : ℕ) :
    Nat.sqrt a ≤ iterate w a k ∧
    (iterate w a k:ℝ) ≤ Real.sqrt (a:ℝ) + 2*Real.sqrt (a:ℝ)/2^(2^k:ℕ) := by
  have e : (a:ℝ) = Real.sqrt (a:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  have l : (Nat.sqrt a:ℝ) ≤ Real.sqrt (a:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' a
  induction k with
  | zero =>
    obtain ⟨v,b⟩ := seed_bound ha hw
    rw [iterate]
    exact ⟨by exact_mod_cast l.trans v,by rw [pow_zero,pow_one];linarith⟩
  | succ k ih =>
    rw [iterate,pow_succ (2:ℕ),pow_mul]
    exact ⟨update_lower ha ih.1,update_upper (by positivity) e (by positivity) ih.2⟩

end SU8.IntegerNewton
