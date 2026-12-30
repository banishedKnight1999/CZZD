import SU8.SheetAssembly
import SU8.FastProduct

/-! The cost of one transform level includes copying every limb. Recursive
subproducts occur linearly in the recurrence. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def level (k : ℕ) (z : Sheet) : Sheet :=
  .pipe (convolution k z) (gather (2^k) (width k+1) (k+1) 0)

theorem level_eval {z : Sheet} (h : Mult (width k+1) z) :
    Mult (2^k*2^k) (level k z) := by
  intro x ha hb
  let c := coeff (2^k) (digit (2^k) (x 0)) (digit (2^k) (x 1))
  have g (j : ℕ) (_ : j < 2^(k+1)) : c j < 2^(width k+1) := by
    apply spare
    exact Nat.le_of_lt_succ (BinaryTransform.short _ _ _ (fun l => (digit_lt _ _ l).le)
      (fun l => (digit_lt _ _ l).le) j)
  rw [level,val_pipe]
  exact (gather_eval _ _ _ _ _ c (fun i hi => by rw [Nat.zero_add];exact convolution_eval h x hi)
    g).1.trans (multiply ha hb)

theorem level_fee (k : ℕ) (z : Sheet) :
    (level k z).fee ≤ 2^(k+1)*z.fee + 800000*(2^k*2^k)*(k+1) := by
  have up := width_pos k
  have t := many_fee (n:=2^(k+1)) (cross (width k) (2^(k+1)) z)
    (fun i _ => cross_fee _ _ _ i)
  have u := many_fee (n:=2^(k+1))
    (fun i => lane (width k) (adjust k) (reverse (2^(k+1)) i))
    (fun _ _ => lane_fee up _ _)
  have a := radix_fee up (k+1) 4
  have b := pad_fee k 0
  have c := pad_fee k 1
  have d := gather_fee (2^k) (width k+1) (k+1) 0
  simp only [level,convolution,pointwise,spectrum,unscale,fee_pipe,fee_cat]
  rw [max_eq_right (by positivity : 0 < (2:ℕ)^(k+1))]
  simp only [width,pow_succ] at t u a b c d ⊢
  have i : 0 < (2:ℕ)^k := by positivity
  have r : 2^k ≤ 2^k*2^k := Nat.le_mul_of_pos_left _ i
  have s := Nat.mul_le_mul_left k r
  linarith [Nat.zero_le (k*2^k),Nat.zero_le (k*(2^k*2^k))]

end SU8.Board
