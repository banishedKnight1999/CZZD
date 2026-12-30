import SU8.InverseSheet

/-! The reciprocal estimate can miss the quotient by at most one. A product and
comparison select the exact quotient. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def guess (n : ℕ) : Sheet :=
  right (16*n) (precision n) (call (product (16*n))
    (grab (16*n) 0) (recip n (iterations n+2)))

theorem guess_eval (hn : 1 ≤ n) (h : Valid n (x 0) (x 1)) :
    val (guess n) x = candidate n (x 0) (x 1) := by
  have p := h.bound.trans_le (Nat.pow_le_pow_right (by decide) (show n+n ≤ 16*n by omega))
  have i : val (recip n (iterations n+2)) x = inverse n (x 1) :=
    congrArg Prod.fst (recip_eval hn h.pos h.upper (iterations n+2))
  have u := large hn ((Nat.le_mul_of_pos_left _ h.pos).trans ((inverse_bound h.upper).trans
    (show unit n ≤ 2*unit n by omega)))
  have q := ((low h).trans (Nat.div_le_self _ _)).trans_lt p
  rw [guess,val_right,wide_mul]
  · rw [i,val_grab,cut_eq p]
    exact cut_eq q
  · rw [val_grab];exact cut_lt _ _
  rwa [i]

def tryNext (n : ℕ) := add (16*n) (guess n) (const 1 1)

def rectify (n : ℕ) : Sheet :=
  let w := 16*n
  let c := leq (2*w) (call (product w) (tryNext n) (grab w 1)) (grab w 0)
  mux w c (tryNext n) (guess n)

theorem rectify_eval (hn : 1 ≤ n) (h : Valid n (x 0) (x 1)) :
    val (rectify n) x = answer n (x 0) (x 1) := by
  let q := candidate n (x 0) (x 1)
  let w := 16*n
  have a := h.bound.trans_le (Nat.pow_le_pow_right (by decide) (show n+n ≤ w by unfold w;omega))
  have b := h.upper.trans_le (Nat.pow_le_pow_right (by decide) (show n ≤ w by unfold w;omega))
  have c : q < 2^(n+n) := ((low h).trans (Nat.div_le_self _ _)).trans_lt h.bound
  have d : q+1 < 2^w :=
    (Nat.succ_le_of_lt c).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold w;omega))
  have e := prod_lt d b
  have t : val (guess n) x = q := guess_eval hn h
  have l : val (tryNext n) x = q+1 := by
    rw [tryNext,val_add,t,val_const,cut_eq (show q < 2^w by omega),cut_eq (by decide : 1 < 2^1),
      cut_eq (show 1 < 2^w by omega)]
  have j : val (call (product w) (tryNext n) (grab w 1)) x = (q+1)*x 1 := by
    rw [wide_mul,l,val_grab,cut_eq b]
    · rwa [l]
    rw [val_grab];exact cut_lt _ _
  have s : 2*w = w+w := two_mul _
  change val (mux w (leq (2*w) (call (product w) (tryNext n) (grab w 1)) (grab w 0))
    (tryNext n) (guess n)) x = Division.adjust _ _ q
  rw [val_mux,val_leq,l,t,j,s,cut_eq e,val_grab,cut_eq a,
    cut_mono a (Nat.le_add_right w w),bit0,cut_eq d,
    cut_eq (show q < 2^w by omega),Division.adjust]
  simp only [decide_eq_true_eq]

end SU8.Board
