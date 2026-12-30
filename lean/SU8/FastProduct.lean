import SU8.TransformRate
import SU8.BitCost

/-! Explicit bit-operation upper bound for arbitrary input widths.
The application will use only the quasi-linear order. -/
open SU8.BitCost
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

def mulConstant := baseCost*2*2^16

theorem tariff_le (hn : 1 ≤ n) :
    tariff (Nat.log 2 n+1) ≤ fast mulConstant 16 n := by
  have a : 2^(Nat.log 2 n + 1) ≤ n*2 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  have b : (Nat.log 2 n+1+1)^16 ≤ (2*(Nat.log 2 n+1))^16 :=
    Nat.pow_le_pow_left (by omega) _
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b).trans ?_
  unfold fast mulConstant
  rw [mul_pow]
  exact le_of_eq (by ac_rfl)

theorem multiplier (I : Type) (hn : 1 ≤ n) :
    Multiplication (I:=I) n (fast mulConstant 16 n) := by
  intro a b s ha hb fa fb
  exact increase (powers I _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le (tariff_le hn) ha hb fa fb

theorem product (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (fast mulConstant 16 n) t ∧ Word t (fun x => a x*b x) :=
  multiplier I hn ha hb fa fb

end SU8.BitNetwork
