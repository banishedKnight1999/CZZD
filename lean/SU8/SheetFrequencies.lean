import SU8.SheetTransform
import SU8.TransformRecursion

/-! Extract fixed-size digits, transform both inputs, and multiply the corresponding
frequencies. There is exactly one recursive multiplier at each frequency. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
theorem stride_fee (n k d : ℕ) : (stride n k d).fee ≤ 2^k*(n+3) :=
  many_fee (w:=n+2) _ (fun _ _ => le_rfl)

theorem radix_fee (hn : 0 < n) (k r : ℕ) :
    (radix n k r).fee ≤ 2^k*(k+1)*(650*(n+5)) := by
  induction k generalizing r with
  | zero => simp [radix];omega
  | succ k ih =>
    have u := many_fee (n:=2^(k+1)) (combine n k r) (fun j _ => combine_fee hn k r j)
    have p := ih (r*2)
    have a := stride_fee n k 0
    have b := stride_fee n k 1
    simp only [radix,fee_pipe,fee_cat]
    rw [max_eq_right (by positivity : 0 < (2:ℕ)^k)]
    rw [pow_succ] at u ⊢
    have t : 0 < (2:ℕ)^k := by positivity
    nlinarith

def padBox (k i : ℕ) : Sheet := many (2^(k+1)) fun j =>
  if j < 2^k then extract (2^k) i (2^k*j) else const 1 0

theorem pad_eval (k i : ℕ) (x : Bus) :
    ArrayOf ((padBox k i).run x) (2^(k+1)) (BitNetwork.padded k (x i)) := by
  intro j hj
  rw [padBox,many_apply _ _ hj,BitNetwork.padded,pad]
  split
  · have m : digit (2^k) (x i) j < modulus (width k) := by
      apply (digit_lt _ _ _).trans_le
      exact (Nat.pow_le_pow_right (by decide) (show 2^k ≤ width k by unfold width;omega)).trans
        (Nat.le_succ _)
    rw [val_extract,ZMod.val_natCast,Nat.mod_eq_of_lt m];rfl
  simp

theorem pad_fee (k i : ℕ) : (padBox k i).fee ≤ 2^(k+1)*(2^k+2) := by
  apply many_fee (w:=2^k+1)
  intro j _
  split
  · exact le_rfl
  have : 0 < (2:ℕ)^k := by positivity
  simp;omega

def cross (n m : ℕ) (recM : Sheet) (i : ℕ) : Sheet :=
  .pipe (call recM (grab (n+1) i) (grab (n+1) (m+i))) (foldBox n)

theorem cross_eval {z : Sheet} (h : Mult (n+1) z) {a b : ℕ → Word n}
    (u : ArrayOf x m a) (v : ArrayOf (fun i => x (m+i)) m b)
    (hj : j < m) :
    val (cross n m z j) x = (a j * b j).val := by
  have l : x (m+j) = (b j).val := v j hj
  have p := spare (small (a j))
  have q := spare (small (b j))
  have d : val (call z (grab (n+1) j) (grab (n+1) (m+j))) x =
      (a j).val * (b j).val := by
    rw [val_call,h] <;> simp [u j hj,l,cut_eq p,cut_eq q,p,q]
  rw [cross,fold_eval,d,mul_val]
  rw [d]
  exact Nat.mul_le_mul (small _) (small _)

theorem cross_fee (n m : ℕ) (z : Sheet) (i : ℕ) :
    (cross n m z i).fee ≤ z.fee+210*(n+5) := by
  have := fold_fee n
  simp [cross];omega

end SU8.Board
