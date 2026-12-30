import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Orthogonality for a power-of-two transform. Pair the two
halves to cancel odd frequencies. This proof works over a ring,
including a composite integer modulus. -/
open Finset
noncomputable section
namespace SU8.BinaryTransform
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {s : ℕ} {w : R}

def Turn : ℕ → R → Prop
  | 0, w => w = 1
  | k+1, w => w^(2^k:ℕ) = -1

theorem Turn.period (h : Turn s w) : w^(2^s:ℕ) = 1 := by
  cases s with
  | zero => rw [Turn] at h;simp [h]
  | succ k =>
    rw [Turn] at h
    rw [pow_succ,pow_mul,h];ring

theorem Turn.half (h : Turn (s+1) w) : Turn s (w^2) := by
  cases s with
  | zero =>
    change w^2 = 1
    simpa using h.period
  | succ k =>
    rw [Turn,← pow_mul,← pow_succ']
    exact h

def waves (s : ℕ) (w : R) (t : ℕ) := ∑ i ∈ range (2^s), w^(i*t)

theorem halves (s t : ℕ) (w : R) :
    waves (s+1) w t = waves s w t + w^(2^s*t) * waves s w t := by
  rw [waves,pow_succ,mul_two,sum_range_add,waves,mul_sum]
  simp only [add_mul,pow_add]

theorem even (h : Turn (s+1) w) (t : ℕ) :
    waves (s+1) w (2*t) = 2 * waves s (w^2) t := by
  have a : w^(2^s*(2*t)) = 1 := by rw [← mul_assoc,← pow_succ,pow_mul,h.period,one_pow]
  rw [halves,a,one_mul,← two_mul,waves,waves]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [← pow_mul,mul_left_comm i])

theorem odd (h : Turn (s+1) w) (t : ℕ) : waves (s+1) w (2*t+1) = 0 := by
  have a : w^(2^s*(2*t+1)) = -1 := by
    rw [mul_add,mul_one,pow_add,← mul_assoc,← pow_succ,pow_mul,h.period,one_pow,one_mul]
    exact h
  rw [halves,a,neg_one_mul,add_neg_cancel]

theorem orthogonal (h : Turn s w) (t : ℕ) :
    waves s w t = if 2^s ∣ t then ((2^s:ℕ):R) else 0 := by
  induction s generalizing t w with
  | zero => simp [waves]
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · have ht : t = 2*(t/2) := by omega
      rw [ht,even h,ih h.half,pow_succ']
      simp only [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      split <;> simp
    · have ht : t = 2*(t/2)+1 := by omega
      have hn : ¬ 2^(k+1) ∣ t := by
        intro hd
        have m : 2 ∣ t := dvd_trans (by rw [pow_succ];exact dvd_mul_left _ _) hd
        omega
      rw [if_neg hn,ht,odd h]

end SU8.BinaryTransform
