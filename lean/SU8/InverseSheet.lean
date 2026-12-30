import SU8.NormalizeSheet

/-! Newton iteration on a normalized divisor. The state consists of the current
lower approximation and the unchanged divisor. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def correction (n : ℕ) :=
  let w := 16*n
  sub w (const w (2*unit n)) (call (product w) (grab w 1) (grab w 0))

def newInverse (n : ℕ) :=
  let w := 16*n
  let v := call (product w) (grab w 0) (correction n)
  right w (precision n) v

theorem correction_eval (hn : 1 ≤ n) (v : 0 < x 1)
    (b : x 1 < 2^n) (u : x 1*x 0 ≤ unit n) :
    val (correction n) x = 2*unit n-x 1*x 0 := by
  have a := large hn ((Nat.le_mul_of_pos_left _ v).trans (u.trans (by omega)))
  have d := b.trans_le (Nat.pow_le_pow_right (by decide) (show n ≤ 16*n by omega))
  have m := large hn (show x 1*x 0 ≤ 2*unit n by omega)
  have t := large hn le_rfl
  rw [correction,val_sub,wide_mul] <;> simp [cut_eq a,cut_eq d,cut_eq m,cut_eq t,a,d]

theorem inverse_step (hn : 1 ≤ n) (v : 0 < x 1)
    (b : x 1 < 2^n) (u : x 1*x 0 ≤ unit n) :
    val (newInverse n) x = update (unit n) (x 1) (x 0) := by
  have a := large hn ((Nat.le_mul_of_pos_left _ v).trans (u.trans (by omega)))
  have e := correction_eval hn v b u
  have l := (Nat.le_mul_of_pos_left _ v).trans
    (update_le u (unit_pos _))
  have s := large hn (l.trans (by omega))
  rw [newInverse,val_right,wide_mul]
  · rw [val_grab,cut_eq a,e]
    exact cut_eq s
  · rw [val_grab];exact cut_lt _ _
  rw [e];exact large hn (Nat.sub_le _ _)

def recip (n : ℕ) : ℕ → Sheet
  | 0 => pair (const (16*n) (first n)) (grab n 1)
  | j+1 => .pipe (recip n j) (pair (newInverse n) (grab n 1))

theorem recip_eval (hn : 1 ≤ n) (v : 0 < x 1) (b : x 1 < 2^n) (j : ℕ) :
    readPair ((recip n j).run x) = (step (unit n) (x 1) (first n) j,x 1) := by
  induction j with
  | zero =>
    have h := large hn ((Nat.le_mul_of_pos_left _ v).trans ((first_le b).trans (by omega)))
    simp [recip,step,cut_eq h,cut_eq b]
  | succ j ih =>
    obtain ⟨d,e⟩ := Prod.mk.inj ih
    rw [recip,Sheet.run,read_pair,inverse_step hn,val_grab,d,e,cut_eq b,step]
    · rwa [e]
    · rwa [e]
    rw [e,d]
    exact step_le (first_le b) (unit_pos _) j

theorem recip_fee (n j : ℕ) :
    (recip n j).fee ≤ (j+1)*(2*feeDiv n) := by
  induction j with
  | zero => simp [recip,feeDiv];omega
  | succ j ih =>
    rw [recip,fee_pipe,fee_pair,fee_grab,Nat.succ_mul]
    simp only [newInverse,correction,fee_right,fee_call,fee_sub,fee_grab,fee_const]
    unfold feeDiv at *
    omega

end SU8.Board
