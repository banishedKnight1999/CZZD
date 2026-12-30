import SU8.SmallMultiplier

/-! Each butterfly uses one modular sum or difference. Four spare bits suffice for
unreduced intermediates. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def plusBox (n : ℕ) : Sheet :=
  let w := n+4
  let u := add w (grab w 0) (grab w 1)
  let m := const w (modulus n)
  mux w (leq w m u) (sub w u m) u

def minusBox (n : ℕ) : Sheet :=
  let w := n+4
  let a := grab w 0
  let b := grab w 1
  let m := const w (modulus n)
  mux w (leq w b a) (sub w a b) (sub w (add w a m) b)

theorem margin (n : ℕ) : 3*2^n+2 < (2:ℕ)^(n+4) := by
  rw [pow_add]
  have : 0 < (2:ℕ)^n := by positivity
  omega

theorem plus_eval (h : x 0 ≤ 2^n) (g : x 1 ≤ 2^n) :
    val (plusBox n) x = plus n (x 0) (x 1) := by
  have u := margin n
  have m : modulus n < (2:ℕ)^(n+4) := by unfold modulus;omega
  have a : x 0+x 1 < 2^(n+4) := by omega
  simp only [plusBox,val_mux,val_leq,val_const,val_add,val_grab,val_sub,cut_cut,cut_eq m,
    cut_eq (show x 0 < 2^(n+4) by omega), cut_eq (show x 1 < 2^(n+4) by omega),
    cut_eq a,cut_eq ((Nat.sub_le (x 0+x 1) (modulus n)).trans_lt a),
    bit0,decide_eq_true_eq,plus]
  split <;> split <;> omega

theorem minus_eval (h : x 0 ≤ 2^n) (g : x 1 ≤ 2^n) :
    val (minusBox n) x = minus n (x 0) (x 1) := by
  have u := margin n
  have m : modulus n < (2:ℕ)^(n+4) := by unfold modulus;omega
  have a : x 0+modulus n < 2^(n+4) := by unfold modulus;omega
  have b : x 0 < 2^(n+4) := by omega
  simp only [minusBox,val_mux,val_leq,val_const,val_add,val_grab,val_sub,cut_cut,cut_eq m,
    cut_eq b,cut_eq (show x 1 < 2^(n+4) by omega),
    cut_eq a,cut_eq ((Nat.sub_le (x 0+modulus n) (x 1)).trans_lt a),
    cut_eq ((Nat.sub_le (x 0) (x 1)).trans_lt b),bit0,decide_eq_true_eq,minus]

theorem plus_fee (n : ℕ) : (plusBox n).fee ≤ 200*(n+5) := by
  simp [plusBox];omega

theorem minus_fee (n : ℕ) : (minusBox n).fee ≤ 200*(n+5) := by
  simp [minusBox];omega

end SU8.Board
