import SU8.TransferTime
import SU8.ShortProduct

/-! Schoolbook multiplication is used only below the fixed cutoff of the transform recursion. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}
def short (n : ℕ) : ℕ → Sheet
  | 0 => const 1 0
  | m+1 =>
    let first := mux n (grab 1 1) (grab n 0) (const n 0)
    let rest := call (short n m) (grab n 0) (extract m 1 1)
    add (n+m+1) first (left (n+m) 1 rest)

def Mult (n : ℕ) (s : Sheet) :=
  ∀ x : Bus, x 0 < 2^n → x 1 < 2^n → val s x = x 0 * x 1

theorem prod_lt {a b : ℕ} (h : a < 2^n) (g : b < 2^m) : a*b < 2^(n+m) := by
  rw [pow_add]
  exact Nat.mul_lt_mul'' h g

theorem shift_lt {a : ℕ} (h : a < 2^n) (d : ℕ) : 2^d*a < 2^(n+d) := by
  rw [add_comm n,pow_add];exact Nat.mul_lt_mul_of_pos_left h (by positivity)

theorem short_eval (x : Bus) (h : x 0 < 2^n) (g : x 1 < 2^m) :
    val (short n m) x = x 0*x 1 := by
  induction m generalizing x with
  | zero =>
    have e : x 1 = 0 := by simpa using g
    simp [short,e]
  | succ m ih =>
    have q : x 1/2 < 2^m :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← pow_succ])
    have v : val (call (short n m) (grab n 0) (extract m 1 1)) x =
        x 0*(x 1/2) := by
      rw [val_call,ih] <;> simp [cut_eq q,cut_eq h,h,q]
    have e : (cut 1 (x 1)).testBit 0 = (x 1).testBit 0 := by
      simp [cut,Nat.testBit_mod_two_pow]
    have f : 2^1 * (x 0*(x 1/2)) < 2^(n+m+1) := shift_lt (prod_lt h q) 1
    have w : (if (x 1).testBit 0 then x 0 else 0) < 2^(n+m+1) := by
      split
      · exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · positivity
    rw [short,val_add,val_left,v,cut_eq (prod_lt h q),cut_eq f,val_mux]
    rw [val_grab,e,val_grab,cut_cut,cut_eq h,val_const,cut_zero,cut_zero,cut_eq w]
    exact (BitNetwork.times_digit _ _).symm

theorem short_fee (n m : ℕ) :
    (short n m).fee ≤ 60*(n+m+1)*(m+1) := by
  induction m with
  | zero => simp [short];omega
  | succ m ih =>
    rw [short]
    simp only [fee_add,fee_mux,fee_grab,fee_const,fee_left,fee_call,fee_extract]
    nlinarith

end SU8.Board
