import SU8.WordGadgets

/-! Clock equations for the word transfers. Copies, shifts and combinations are all charged. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}
variable (a b c : Sheet)

@[simp] theorem fee_empty : Sheet.empty.fee = 0 := rfl

@[simp] theorem fee_unit (u : UnitOp) : (Sheet.unit u).fee = u.fee := rfl

@[simp] theorem fee_pipe : (Sheet.pipe a b).fee = a.fee+b.fee+1 := rfl

@[simp] theorem fee_cat (n : ℕ) : (Sheet.cat n a b).fee = a.fee+b.fee+max 1 n := rfl

@[simp] theorem fee_pair : (pair a b).fee = a.fee+b.fee+1 := rfl

@[simp] theorem fee_grab (n i : ℕ) : (grab n i).fee = n+1 := rfl

@[simp] theorem fee_extract (n i d : ℕ) : (extract n i d).fee = n+1 := rfl

@[simp] theorem fee_const (n v : ℕ) : (const n v).fee = n+1 := rfl

@[simp] theorem fee_left (n d : ℕ) : (left n d a).fee = a.fee+(n+d+1)+1 := rfl

@[simp] theorem fee_right (n d : ℕ) : (right n d a).fee = a.fee+(n+1)+1 := rfl

@[simp] theorem fee_crop (n : ℕ) : (crop n a).fee = a.fee+(n+1)+1 := rfl

@[simp] theorem fee_call : (call c a b).fee = a.fee+b.fee+1+c.fee+1 := rfl

@[simp] theorem fee_add (n : ℕ) :
    (add n a b).fee = a.fee+b.fee+1+20*(n+1)+1 := rfl

@[simp] theorem fee_sub (n : ℕ) :
    (sub n a b).fee = a.fee+b.fee+1+20*(n+1)+1 := rfl

@[simp] theorem fee_leq (n : ℕ) :
    (leq n a b).fee = a.fee+b.fee+1+20*(n+1)+1 := rfl

@[simp] theorem fee_mux (n : ℕ) :
    (mux n c a b).fee = c.fee+(a.fee+b.fee+1)+1+5*(n+1)+1 := rfl

end SU8.Board
