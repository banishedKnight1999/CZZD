import SU8.LogicSheet
import SU8.RegisterBounds
import SU8.DivisorCircuit

/-! Lower each register operation to a finite array of Boolean scans and transfers.
The bound applies to the generated instructions, including the final truncation. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
def kernel (n : ℕ) : Op → Sheet
  | .plus => .unit (.plus n)
  | .sub => .unit (.minus n)
  | .mul => product n
  | .div => quotient n
  | .gcd => CommonDivisor.gcdSheet n
  | .le => .unit (.cmp n)
  | .table t => truth n t
  | .exp => exponent n
  | .log => logarithm n

def primitive (n : ℕ) (op : Op) := crop n (kernel n op)

theorem primitive_eval (h : 1 ≤ l.width) (op : Op)
    (a : x 0 < 2^l.width) (b : x 1 < 2^l.width) :
    val (primitive l.width op) x = op.apply l (x 0) (x 1) := by
  rw [primitive,val_crop]
  cases op with
  | plus | sub | le => rw [kernel,val_unit,UnitOp.eval,cut_eq a,cut_eq b];rfl
  | mul => rw [kernel,product_eval _ _ a b];rfl
  | div => rw [kernel,quotient_eval h a b];rfl
  | gcd => rw [kernel,CommonDivisor.gcdSheet_eval h a b];rfl
  | table t => rw [kernel,truth_eval h t a b];rfl
  | log => rw [kernel,logarithm_eval a];rfl
  | exp =>
    rw [kernel,exponent_eval a]
    exact cut_eq (Op.short .exp l (x 0) (x 1))

theorem kernel_quasi (op : Op) : Quasi (fun n => (kernel n op).fee) := by
  cases op with
  | plus | sub | le =>
    apply (Quasi.linear 40).weaken
    intro n hn
    simp [kernel,UnitOp.fee];omega
  | mul => exact product_quasi
  | div => exact quotient_quasi
  | gcd => exact CommonDivisor.gcdSheet_quasi
  | table t =>
    apply (Quasi.linear 250).weaken
    intro n hn
    exact (truth_fee _ _).trans (by omega)
  | exp => exact exponent_quasi
  | log => exact logarithm_quasi

theorem primitive_quasi (op : Op) : Quasi (fun n => (primitive n op).fee) := by
  apply ((kernel_quasi op).add (Quasi.linear 3)).weaken
  intro n hn
  rw [primitive,fee_crop];omega

end SU8.Board
