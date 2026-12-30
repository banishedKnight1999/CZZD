import SU8.IntegerStage

/-! Rounding for Euclidean integer division, with arbitrary signs. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

theorem ediv_nat (x : ℤ) (k : ℕ) :
    ((x.toNat/k:ℕ):ℤ) - ((((-x).toNat + (k-1))/k:ℕ):ℤ) = x / (k:ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    cases x with
    | ofNat a =>
      have h : (-Int.ofNat a).toNat = 0 := by change (-(a:ℤ)).toNat = 0;simp
      rw [h]
      simp [Nat.div_eq_of_lt (show k < k+1 by omega)]
    | negSucc a =>
      have h : (-Int.negSucc a).toNat = a+1 := by omega
      rw [h,Int.negSucc_ediv_ofNat_succ]
      have e : a+1+(k+1-1) = a+(k+1) := by omega
      rw [e,Nat.add_div_right _ (by omega)]
      rw [show (Int.negSucc a).toNat=0 from rfl,Nat.zero_div,Int.ofNat_zero,zero_sub,Int.negSucc_eq]
      simp

theorem Z.div_nat (h : Z S z) (g : N S b) : Z S (fun i x => z i x/(b i x:ℤ)) :=
  (difference (h.plus.div g) ((h.minus.add (g.sub (N.const S 1))).div g)).congr
    fun _ _ => ediv_nat _ _

theorem ediv_int (x y : ℤ) : x/(y.toNat:ℤ)-x/((-y).toNat:ℤ) = x/y := by
  by_cases e : 0 ≤ y
  · rw [Int.toNat_of_nonpos (by omega : -y ≤ 0),Int.toNat_of_nonneg e];simp
  · rw [Int.toNat_of_nonpos (by omega : y ≤ 0),Int.toNat_of_nonneg (by omega : 0 ≤ -y)]
    simp

theorem Z.div (h : Z S z) (g : Z S w) : Z S (fun i x => z i x/w i x) :=
  ((h.div_nat g.plus).sub (h.div_nat g.minus)).congr fun _ _ => ediv_int _ _

theorem Z.mod (h : Z S z) (g : Z S w) : Z S (fun i x => z i x%w i x) :=
  (h.sub (g.mul (h.div g))).congr fun _ _ => (Int.emod_def _ _).symm

end SU8.Circuit
