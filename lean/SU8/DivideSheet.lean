import SU8.QuotientSheet

/-! A finite instruction sequence computes the Euclidean quotient for every operand
width. For zero divisor its final selector returns zero. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def quotient (n : ℕ) : Sheet :=
  let a := leq n (grab n 1) (const n 0)
  let z := Sheet.pipe (normalizer n (rounds n)) (rectify n)
  mux n a (const 1 0) z

theorem quotient_eval (hn : 1 ≤ n) (a : x 0 < 2^n) (b : x 1 < 2^n) :
    val (quotient n) x = x 0/x 1 := by
  rw [quotient,val_mux,val_leq,val_grab,val_const,cut_cut,cut_eq b,cut_zero,cut_zero,bit0]
  by_cases u : x 1 = 0
  · simp [u]
  have p := Nat.pos_of_ne_zero u
  have t := norm_eval (initial a b p) (rounds n)
  have e := congrArg Prod.fst t
  have d := congrArg Prod.snd t
  dsimp only [readPair] at e d
  obtain ⟨g,v,h⟩ := normal a b p
  have r : ¬x 1 ≤ 0 := not_le.mpr p
  rw [if_neg (by simpa only [decide_eq_true_eq] using r),val_pipe,
    rectify_eval hn (by rw [e,d];exact g),e,d,answer_eq g v,h]
  exact cut_eq ((Nat.div_le_self _ _).trans_lt a)

theorem guess_fee (n : ℕ) :
    (guess n).fee ≤ (rounds n+8)*(2*feeDiv n) := by
  have h := recip_fee n (iterations n+2)
  simp only [iterations,guess,fee_right,fee_call,fee_grab,feeDiv] at *
  rw [show rounds n+8 = (rounds n+4+2+1)+1 by omega,Nat.succ_mul (rounds n+4+2+1)]
  omega

theorem rect_fee (n : ℕ) :
    (rectify n).fee ≤ (rounds n+9)*(6*feeDiv n) := by
  have a := guess_fee n
  simp only [rectify,tryNext,fee_mux,fee_leq,fee_call,fee_grab,fee_add,fee_const]
  have h : (product (16*n)).fee + 5000*(n+1) ≤ feeDiv n := le_rfl
  nlinarith

theorem quotient_quasi : Quasi (fun n => (quotient n).fee) := by
  have r : Quasi (fun n => (rectify n).fee) := by
    apply ((feeDiv_quasi.log.mul 6).add (feeDiv_quasi.mul 54)).weaken
    intro n _
    exact (rect_fee n).trans_eq (by ring)
  apply ((norm_quasi.add r).add ((Quasi.linear 60).add (Quasi.constant 60))).weaken
  intro n _
  simp [quotient]
  omega

end SU8.Board
