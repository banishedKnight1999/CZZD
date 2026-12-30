import SU8.SquareDoubling
import SU8.SquareWork

/-! After the last doubling, one comparison distinguishes the two
possible integer answers. No algebraic root-selection routine is needed. -/
open SU8.Newton
namespace SU8.IntegerNewton
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {w a g k : ℕ}
theorem small_tail (ha : 0 < a) (hw : a < 2^w) :
    2*Real.sqrt (a:ℝ) / 2^(2^(rounds (w+1)):ℕ) < 1 := by
  have p : w+1 < 2^(rounds (w+1)) := Nat.lt_pow_succ_log_self (by decide) _
  have e : Real.sqrt (a:ℝ) ≤ (a:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by exact_mod_cast (show a ≤ a^2 by rw [sq];exact Nat.le_mul_of_pos_right _ ha)⟩
  rw [div_lt_one (by positivity)]
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) p.le)
  have u : (a:ℝ) < 2^w := by exact_mod_cast hw
  rw [pow_succ]
  linarith

theorem correct_eq (l : Nat.sqrt a ≤ g) (h : (g:ℝ) < Real.sqrt (a:ℝ)+1) :
    correct a g = Nat.sqrt a := by
  unfold correct
  split
  next e => exact le_antisymm (Nat.le_sqrt.mpr e) l
  next e =>
    have t : (Nat.sqrt a:ℝ) + 1 > Real.sqrt (a:ℝ) := by
      rw [gt_iff_lt,Real.sqrt_lt (by positivity) (by positivity)]
      exact_mod_cast Nat.lt_succ_sqrt' a
    have u : (g:ℝ) < (Nat.sqrt a:ℝ)+2 := by linarith
    have v : g < Nat.sqrt a+2 := by exact_mod_cast u
    have z := mt Nat.le_sqrt.mp e
    omega

theorem compute_eq (hw : a < 2^w) : compute w a = Nat.sqrt a := by
  rw [compute]
  split
  next e => simp [e]
  next e =>
    have ha := Nat.pos_of_ne_zero e
    obtain ⟨l,b⟩ := iterate_bounds ha hw (rounds (w+1))
    exact correct_eq l (b.trans_lt (by linarith only [small_tail ha hw]))

open SU8.Circuit
theorem exact_cost {S : Stage} {x : Val S ℕ} (h : N S x) :
    N S (fun i a => Nat.sqrt (x i a)) := by
  obtain ⟨C,_,b⟩ := h.width
  exact (compute_cost h ((Linear.bits S).mul C)).congr fun i a => compute_eq (b i a)

end SU8.IntegerNewton
