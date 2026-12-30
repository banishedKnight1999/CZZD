import SU8.DivisorRecurrence

/-! A power of two between 4n and 8n fixes both the number of updates and the
counter width. All constants are independent of the operand values. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
def depth (n : ℕ) := Nat.log 2 n+3

def headroom (n : ℕ) := depth n+3

def span (n : ℕ) := size (depth n)

theorem depth_bounds (hn : 1 ≤ n) : 4*n ≤ 2^depth n ∧ 2^depth n ≤ 8*n := by
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at t
  have e := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  rw [depth,pow_add];omega

theorem span_bounds (hn : 1 ≤ n) : n+1 ≤ span n ∧ span n ≤ 16*n := by
  have a := depth_bounds hn
  unfold span size;omega

theorem head_bound (hn : 1 ≤ n) : headroom n ≤ 7*n := by
  have := Nat.log_le_self 2 n
  unfold headroom depth
  omega

theorem enough_start (n a b : ℕ) : Enough (headroom n) (span n) (beginAt a b) := by
  simp only [Enough,headroom,span,size,beginAt,abs_zero,zero_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,pow_add]
  have : 0 < (2:ℤ)^depth n := by positivity
  norm_num;linarith

def solve (n : ℕ) := jump (headroom n) (depth n)

theorem solve_quasi : Quasi (fun n => (solve n).fee) := by
  obtain ⟨A,e,h⟩ := level_rate
  have t (A e : ℕ) : Quasi (fast A e) := ⟨A,e,fun _ _ => le_rfl⟩
  apply (((t (A*4^e) (e+1)).add (t 35000 2)).mul 32).weaken
  intro n hn
  apply (recurrence h (headroom n) (le_rfl (a:=depth n))).trans
  let l := Nat.log 2 n+1
  have g : depth n+1 ≤ 4*l := by unfold depth l;omega
  have u : headroom n+1 ≤ 7*l := by unfold headroom depth l;omega
  have a := Nat.mul_le_mul (Nat.mul_le_mul (depth_bounds hn).2 g)
    (Nat.add_le_add (Nat.mul_le_mul_left A (Nat.pow_le_pow_left g e))
      (Nat.mul_le_mul_left 5000 u))
  apply a.trans_eq
  unfold fast l
  rw [mul_pow,pow_succ]
  ring

end SU8.CommonDivisor
