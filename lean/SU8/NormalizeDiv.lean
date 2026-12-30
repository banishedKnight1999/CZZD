import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Common binary scaling of the numerator and denominator.
One conditional shift per bit of the shift distance suffices. -/
namespace SU8.Division
set_option maxHeartbeats 900000

variable {n a b k T D X : ℕ}

def scale (n k a b : ℕ) :=
  if b*2^(2^k) < 2^n then (a*2^(2^k), b*2^(2^k)) else (a,b)

def normalize (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a,b)
  | k+1, a, b => normalize n k (scale n k a b).1 (scale n k a b).2

structure Valid (n a b : ℕ) : Prop where
  pos : 0 < b
  upper : b < 2^n
  small : a < b*2^n

theorem Valid.bound (h : Valid n a b) : a < 2^(n+n) := by
  rw [pow_add]
  exact h.small.trans (Nat.mul_lt_mul_of_pos_right h.upper (by positivity))

theorem Valid.step (h : Valid n a b) (k : ℕ) :
    Valid n (scale n k a b).1 (scale n k a b).2 ∧
    (scale n k a b).1 / (scale n k a b).2 = a / b := by
  unfold scale
  split
  next e =>
    have hb := h.pos
    simp only
    refine ⟨⟨by positivity,e,?_⟩,Nat.mul_div_mul_right _ _ (by positivity)⟩
    rw [Nat.mul_right_comm b]
    exact Nat.mul_lt_mul_of_pos_right h.small (by positivity)
  next => exact ⟨h,rfl⟩

theorem Valid.final (h : Valid n a b) (w : 2^n ≤ b*2^(2^k)) :
    Valid n (normalize n k a b).1 (normalize n k a b).2 ∧
    2^n ≤ (normalize n k a b).2*2 ∧
    (normalize n k a b).1 / (normalize n k a b).2 = a/b := by
  induction k generalizing a b with
  | zero => exact ⟨h,by simpa [normalize] using w,rfl⟩
  | succ k ih =>
    obtain ⟨g,e⟩ := h.step k
    have m : 2^n ≤ (scale n k a b).2*2^(2^k) := by
      unfold scale
      split
      · rwa [pow_succ,Nat.mul_two,pow_add,← mul_assoc] at w
      · exact le_of_not_gt (by assumption)
    obtain ⟨p,q,r⟩ := ih g m
    exact ⟨p,q,r.trans e⟩

def rounds (n : ℕ) := Nat.log 2 n + 1

theorem initial (ha : a < 2^n) (hb : b < 2^n) (hp : 0 < b) :
    Valid n a b :=
  ⟨hp,hb,ha.trans_le (Nat.le_mul_of_pos_left _ hp)⟩

theorem normal (ha : a < 2^n) (hb : b < 2^n) (hp : 0 < b) :
    Valid n (normalize n (rounds n) a b).1 (normalize n (rounds n) a b).2 ∧
    2^n ≤ (normalize n (rounds n) a b).2*2 ∧
    (normalize n (rounds n) a b).1 / (normalize n (rounds n) a b).2 = a/b :=
  (initial ha hb hp).final ((Nat.pow_le_pow_right (by decide)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le).trans (Nat.le_mul_of_pos_left _ hp))

end SU8.Division
