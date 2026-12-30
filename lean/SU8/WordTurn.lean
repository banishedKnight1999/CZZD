import SU8.WordReduction

/-! The transform uses reductions modulo a Fermat-type modulus. Splitting at bit n
and subtracting the high part implements this reduction. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def foldBox (n : ℕ) : Sheet :=
  call (minusBox n) (grab n 0) (extract (n+1) 0 n)

theorem spare {a : ℕ} (h : a ≤ 2^n) : a < 2^(n+1) := by
  rw [pow_succ];have : 0 < (2:ℕ)^n := by positivity
  omega

theorem fold_eval (a : Sheet) (h : val a x ≤ 2^n*2^n) :
    val (.pipe a (foldBox n)) x = fold n (val a x) := by
  have t : 0 < (2:ℕ)^n := by positivity
  have h' : val a x / 2^n ≤ 2^n := (Nat.div_le_div_right h).trans (by
    rw [Nat.mul_div_cancel _ t])
  have h₀ := cut_lt n (val a x)
  rw [val_pipe,foldBox,val_call,minus_eval]
  · rw [pair_zero,pair_one,val_grab,val_extract]
    change minus n (cut n (val a x)) (cut _ (val a x / 2^n)) = _
    rw [cut_eq (spare h')];rfl
  · rw [pair_zero,val_grab];exact h₀.le
  rw [pair_one,val_extract]
  change cut _ (val a x/2^n) ≤ _
  rwa [cut_eq (spare h')]

theorem fold_fee (n : ℕ) : (foldBox n).fee ≤ 205*(n+5) := by
  have := minus_fee n
  simp [foldBox];omega

def smallTurn (n r : ℕ) : Sheet :=
  .pipe (Board.left (n+1) r (grab (n+1) 0)) (foldBox n)

theorem smallTurn_eval (a : Word n) (u : x 0 = a.val) (h : j ≤ n) :
    val (smallTurn n j) x = ((2:Word n)^j*a).val := by
  have e : val (Board.left (n+1) j (grab (n+1) 0)) x = a.val*2^j := by
    simp [u,cut_eq (spare (small a)),mul_comm]
  rw [smallTurn,fold_eval,e,fold_power a h]
  rw [e]
  exact Nat.mul_le_mul (small a) (Nat.pow_le_pow_right (by decide) h)

theorem smallTurn_fee (h : j ≤ n) : (smallTurn n j).fee ≤ 210*(n+5) := by
  have := fold_fee n
  simp [smallTurn];omega

def turnBox (n r : ℕ) : Sheet :=
  let i := r%(2*n)
  if i < n then smallTurn n i
  else call (minusBox n) (const 1 0) (smallTurn n (i-n))

theorem turn_eval (hn : 0 < n) (a : Word n) (u : x 0 = a.val) (r : ℕ) :
    val (turnBox n r) x = ((2:Word n)^r*a).val := by
  have e := Nat.mod_lt r (show 0 < 2*n by omega)
  rw [turnBox,truncate n r]
  split
  next h => exact smallTurn_eval a u h.le
  next h =>
    have q : r%(2*n)-n ≤ n := by omega
    have v : (2:Word n)^(r%(2*n)) = -(2^(r%(2*n)-n)) := by
      rw [← neg_one_mul,← antipode n,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [val_call,minus_eval,pair_zero,val_const,cut_zero,pair_one,smallTurn_eval a u q,v,
      neg_mul,← zero_sub]
    · exact minus_val 0 _
    · simp
    rw [pair_one,smallTurn_eval a u q]
    exact small _

theorem turn_fee (hn : 0 < n) (r : ℕ) : (turnBox n r).fee ≤ 420*(n+5) := by
  have u := Nat.mod_lt r (show 0 < 2*n by omega)
  simp only [turnBox]
  split
  next h => have := smallTurn_fee h.le;omega
  · have := smallTurn_fee (show r%(2*n)-n ≤ n by omega)
    have := minus_fee n
    simp;omega

end SU8.Board
