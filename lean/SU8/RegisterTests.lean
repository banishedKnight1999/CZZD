import SU8.DivideSheet

/-! Data-dependent shifts are never free operations. These selectors consume a
comparison and copy an entire chosen word. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def threshold (n t : ℕ) : Sheet := leq n (const n t) (grab n 0)

theorem threshold_eval (h : x 0 < 2^n) (g : a < 2^n) :
    val (threshold n a) x = (decide (a ≤ x 0)).toNat := by
  simp [threshold,cut_eq h,cut_eq g]

theorem threshold_cost (n a : ℕ) : (threshold n a).fee ≤ 25*(n+1) := by
  simp [threshold];omega

theorem next_high (n : ℕ) : 2^n < (2:ℕ)^(n+1) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem growPow {x n m : ℕ} (h : x < 2^n) (g : n ≤ m) : x < 2^m :=
  h.trans_le (Nat.pow_le_pow_right (by decide) g)

theorem plus_split {a b x : ℕ} (h : x < 2^(a+b)) : x / 2^a < 2^b := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add];exact h

theorem split_log (h : 2^a ≤ b) :
    Nat.log 2 (b/2^a) + a = Nat.log 2 b := by
  have p : b/2^a ≠ 0 := (Nat.div_pos h (by positivity)).ne'
  symm
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self _ p)
  rw [add_right_comm,pow_add]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_pow_succ_log_self (by decide) _)

theorem rounds_top (hn : 1 ≤ n) : 2^(rounds n) ≤ n*2 := by
  rw [rounds,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))

theorem rounds_gt (n : ℕ) : n < 2^(rounds n) := Nat.lt_pow_succ_log_self (by decide) n

theorem bit_size {v : Bool} (hn : 1 ≤ n) : v.toNat < 2^n := by
  apply lt_of_le_of_lt _ (Nat.one_lt_two_pow (by omega : n ≠ 0))
  cases v <;> decide

end SU8.Board
