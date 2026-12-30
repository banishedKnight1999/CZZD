import SU8.LogSheet

/-! A conditional shift per exponent bit builds a one-hot word. Exponents outside
the output width give zero. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def bump (m : ℕ) :=
  mux (m+m) (grab 1 1) (left m m (grab m 0)) (grab m 0)

theorem bump_eval (p : x 0 < 2^m) (v : Bool) (h : x 1 = v.toNat) :
    val (bump m) x = if v then 2^m*x 0 else x 0 := by
  simp only [bump,val_mux,val_grab,val_left,h,cut_eq (bit_size (v:=v) (n:=1) le_rfl),bit0,
    cut_eq p,cut_eq (shift_lt p m),cut_mono p (Nat.le_add_right _ _)]

def powerAt : ℕ → Sheet
  | 0 => const 1 1
  | k+1 =>
    .pipe (pair (.pipe (grab k 0) (powerAt k)) (threshold (k+1) (2^k))) (bump (2^k))

theorem powerAt_eval (k : ℕ) (h : x 0 < 2^k) : val (powerAt k) x = 2^(x 0) := by
  induction k generalizing x with
  | zero => have e : x 0 = 0 := by simpa using h
            rw [powerAt,val_const,e];rfl
  | succ k ih =>
    have l : val (.pipe (grab k 0) (powerAt k)) x = 2^(cut k (x 0)) := by
      rw [val_pipe,ih]
      · change 2^(val (grab _ _) x) = _
        rw [val_grab]
      change val (grab _ _) x < _
      rw [val_grab];exact cut_lt _ _
    have d := threshold_eval h (next_high k)
    rw [powerAt,val_pipe,bump_eval _ (decide (2^k ≤ x 0)) ((pair_one _ _ x).trans d),
      pair_zero,l]
    · simp only [decide_eq_true_eq]
      split
      next e =>
        rw [← pow_add,cut,Nat.mod_eq_sub_mod e,
          Nat.mod_eq_of_lt (show x 0-2^k < 2^k by rw [pow_succ] at h;omega),
          Nat.add_sub_of_le e]
      next e => rw [cut_eq (lt_of_not_ge e)]
    rw [pair_zero,l]
    exact Nat.pow_lt_pow_right (by decide) (cut_lt _ _)

theorem powerAt_fee (k : ℕ) : (powerAt k).fee ≤ 130*2^k := by
  induction k with
  | zero => simp [powerAt]
  | succ k ih =>
    have := threshold_cost (k+1) (2^k)
    have h := Nat.lt_two_pow_self (n:=k)
    simp only [powerAt,fee_pipe,fee_grab,fee_pair,bump,fee_mux,fee_left,pow_succ]
    omega

def exponent (n : ℕ) :=
  mux n (threshold n n) (const 1 0) (powerAt (rounds n))

theorem exponent_eval (h : x 0 < 2^n) :
    val (exponent n) x = if x 0 < n then 2^(x 0) else 0 := by
  simp only [exponent,val_mux,threshold_eval h Nat.lt_two_pow_self,bit0,
    decide_eq_true_eq,val_const,cut_zero]
  by_cases e : x 0 < n
  · rw [if_neg (not_le.mpr e),if_pos e,powerAt_eval _ (e.trans (rounds_gt n))]
    exact cut_eq (Nat.pow_lt_pow_right (by decide) e)
  rw [if_pos (le_of_not_gt e),if_neg e]

theorem exponent_quasi : Quasi (fun n => (exponent n).fee) := by
  apply (Quasi.linear 350).weaken
  intro n hn
  have := threshold_cost n n
  have h := powerAt_fee (rounds n)
  have t := rounds_top hn
  simp [exponent];omega

end SU8.Board
