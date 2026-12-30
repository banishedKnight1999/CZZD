import SU8.SheetLayer
import SU8.Prices

/-! An explicit multiplier for every width. Its recursive calls use the same
generator, with a strictly smaller width exponent. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
open SU8.BitNetwork (tariff tree_charge local_charge baseCost Quasi)

def productAt (r : ℕ) : Sheet :=
  if r < 16 then Board.short (2^r) (2^r)
  else
    let k := (r+1)/2
    level k (productAt (k+3))
termination_by r
decreasing_by omega

def product (n : ℕ) := productAt (Nat.log 2 n+1)

theorem Mult.restrict {s : Sheet} (h : Mult n s) (l : m ≤ n) : Mult m s := by
  intro x a b
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact h x (a.trans_le e) (b.trans_le e)

theorem productAt_eval (r : ℕ) : Mult (2^r) (productAt r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [productAt]
    split
    · exact fun x a b => short_eval x a b
    next hr =>
      let k := (r+1)/2
      have h : width k+1 ≤ 2^(k+3) := by
        rw [pow_add]
        have : 0 < (2:ℕ)^k := by positivity
        unfold width;omega
      have a := level_eval ((ih (k+3) (by unfold k;omega)).restrict h)
      apply a.restrict
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)

theorem product_eval (n : ℕ) : Mult n (product n) :=
  (productAt_eval _).restrict (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

theorem short_tariff (hr : j < 16) :
    60*(2^j+2^j+1)*(2^j+1) ≤ 100*tariff j := by
  have a : 2^j ≤ (2:ℕ)^16 := Nat.pow_le_pow_right (by decide) hr.le
  have b : 0 < (2:ℕ)^j := by positivity
  have u : 2^j*(2^j) ≤ 65536*2^j := Nat.mul_le_mul_right _ a
  have t : baseCost * 2^j ≤ tariff j :=
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold baseCost at t
  nlinarith

theorem productAt_fee (r : ℕ) : (productAt r).fee ≤ 100*tariff r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [productAt]
    split
    next hr => exact (short_fee _ _).trans (short_tariff hr)
    next hr =>
      let k := (r+1)/2
      have h : k+k ≤ r+1 := by unfold k;omega
      have u := tree_charge (k:=k) (r:=r) (by unfold k;omega) h
      have t := local_charge (k:=k) (r:=r) (by unfold k;omega) h
      have v := Nat.mul_le_mul_left (2^(k+1)) (ih (k+3) (by unfold k;omega))
      apply (level_fee k _).trans
      linarith

theorem product_quasi : Quasi (fun n => (product n).fee) := by
  apply (Quasi.fast_prod.mul 100).weaken
  intro n hn
  exact (productAt_fee _).trans (Nat.mul_le_mul_left _ (BitNetwork.tariff_le hn))

end SU8.Board
