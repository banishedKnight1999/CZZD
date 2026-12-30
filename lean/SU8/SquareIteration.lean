import SU8.NewtonStart
import SU8.RealChoices

/-! Integer Newton iteration for the verifier. Keep the smaller
iterate to avoid an oscillation immediately above a perfect square. -/
open SU8.Newton
namespace SU8.IntegerNewton
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {w a g k : ℕ}
def seed (w a : ℕ) := span (fun j => decide (j*j < a)) w

def update (a g : ℕ) := min g ((g + a/g)/2)

def iterate (w a : ℕ) : ℕ → ℕ
  | 0 => seed w a
  | k+1 => update a (iterate w a k)

def correct (a g : ℕ) := if g*g ≤ a then g else g-1

def compute (w a : ℕ) :=
  if a = 0 then 0 else correct a (iterate w a (rounds (w+1)))

theorem decreasing (w a k : ℕ) : iterate w a k ≤ seed w a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (min_le_left _ _).trans ih

theorem seed_bound (ha : 0 < a) (hw : a < 2^w) :
    Real.sqrt (a:ℝ) ≤ seed w a ∧ (seed w a:ℝ) ≤ 2*Real.sqrt (a:ℝ) := by
  have t : 1 ≤ Real.sqrt (a:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast ha
  have u : Real.sqrt (a:ℝ) ≤ (2:ℝ)^w := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have e : (a:ℝ) < 2^w := by exact_mod_cast hw
    have v : 1 ≤ (2:ℝ)^w := one_le_pow₀ (by norm_num)
    nlinarith
  have eq (j : ℕ) : decide (j*j < a) = true ↔ (j:ℝ) < Real.sqrt (a:ℝ) := by
    rw [decide_eq_true_eq,← not_le (a:=Real.sqrt _) (b:=(j:ℝ)),Real.sqrt_le_iff]
    simp only [Nat.cast_nonneg,true_and,not_le,pow_two]
    norm_cast
  obtain ⟨v,h|h⟩ := span_bound eq (by linarith) u
  · exact ⟨v,by unfold seed;linarith⟩
  exact ⟨v,h⟩

theorem update_lower (ha : 0 < a) (hg : Nat.sqrt a ≤ g) : Nat.sqrt a ≤ update a g := by
  have pos : 0 < g := (Nat.sqrt_pos.mpr ha).trans_le hg
  have b := Nat.mod_lt a pos
  have c := Nat.div_add_mod a g
  apply le_min hg
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  by_contra! u
  have q := Nat.mul_le_mul_left g (show g+a/g+1 ≤ Nat.sqrt a*2 from u)
  nlinarith [Nat.sqrt_le' a,sq_nonneg ((g:ℤ)-Nat.sqrt a)]

end SU8.IntegerNewton
