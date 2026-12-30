import SU8.TransformRecursion
import SU8.ShortProduct
import Mathlib.Tactic.GCongr

/-! Powers of two suffice for the input width. Splitting an s-bit
width exponent in half leaves a bounded expansion in the total
width of recursive calls. The sixteenth power is a convenient
explicit polylogarithmic bound. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

variable {I : Type} {s t : Bank I} {n k r j : ℕ}

def baseCost := 4194304
def tariff (r : ℕ) := baseCost * 2^r * (r+1)^16

theorem shrink {k r : ℕ} (h : 4*(k+4) ≤ 3*(r+1)) :
    64*(k+4)^16 ≤ (r+1)^16 := by
  have g := Nat.pow_le_pow_left h 16
  rw [mul_pow,mul_pow] at g
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (3:ℕ)^16)
  rw [← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (by decide : 3^16*64 ≤ (4:ℕ)^16)) g

theorem tree_charge (h : 4*(k+4) ≤ 3*(r+1)) (l : k+k ≤ r+1) :
    2*(2^(k+1)*tariff (k+3)) ≤ tariff r := by
  have a : 2^(k+1)*2^(k+3) ≤ 32*2^r := by
    rw [← pow_add,show (32:ℕ) = 2^5 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = baseCost * (2*(2^(k+1)*2^(k+3))*(k+4)^16) := by
      unfold tariff
      rw [show k+3+1=k+4 by omega]
      ac_rfl
    _ ≤ baseCost * (2*(32*2^r)*(k+4)^16) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a))
    _ = baseCost * 2^r * (64*(k+4)^16) := by
      rw [show (64:ℕ) = 2*32 by decide];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (shrink h)

theorem local_charge (h : k ≤ r) (l : k+k ≤ r+1) :
    2*(4000*(2^k*2^k)*(k+1)*2) ≤ tariff r := by
  have a : 2^k*2^k ≤ 2^r*2 := by rw [← pow_add,← pow_succ];exact Nat.pow_le_pow_right (by decide) l
  have b : k+1 ≤ (r+1)^16 := by
    apply (Nat.succ_le_succ h).trans
    exact Nat.le_self_pow (by decide) _
  calc
    _ ≤ 2*(4000*(2^r*2)*(r+1)^16*2) := by gcongr
    _ = 32000 * 2^r * (r+1)^16 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 32000 ≤ baseCost))

theorem inductive_cost (hr : 16 ≤ r) : layer ((r+1)/2) (tariff ((r+1)/2+3)) ≤ tariff r := by
  let k := (r+1)/2
  have h : k + k ≤ r+1 := by dsimp [k];omega
  have a := tree_charge (k:=k) (r:=r) (by unfold k;omega) h
  have b := local_charge (by unfold k;omega : k ≤ r) h
  change layer k (tariff (k+3)) ≤ tariff r
  exact (layer_bound k (tariff (k+3))).trans (by omega)

theorem powers (I : Type) (r : ℕ) : Multiplication (I:=I) (2^r) (tariff r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < 16
    · apply increase (short_product I (2^r)) le_rfl
      have u : 23*2^r ≤ baseCost :=
        (Nat.mul_le_mul_left 23 (Nat.pow_le_pow_right (by decide : 0 < 2) hr.le)).trans
          (by decide)
      exact (Nat.mul_le_mul_right _ u).trans (Nat.le_mul_of_pos_right _ (by positivity))
    let k := (r+1)/2
    have m : width k+1 ≤ 2^(k+3) := by
      have h : 0 < (2:ℕ)^k := by positivity
      rw [pow_add];unfold width;omega
    have e : Multiplication (I:=I) (width k+1) (tariff (k+3)) := by
      intro a b s ha hb fa fb
      exact ih (k+3) (by unfold k;omega) ha hb (fa.mono m) (fb.mono m)
    apply increase (recursion (k:=k) e) _ (inductive_cost (by omega))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)

end SU8.BitNetwork
