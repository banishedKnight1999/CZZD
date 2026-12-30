import SU8.ColumnBorrow
import SU8.IndexProduct

/-! Long division restores the shifted remainder on a borrow. Each pass emits one
quotient bit and keeps the remainder below the divisor. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
structure QR where
  quotient : Digits
  residue : Digits
  steps : ℕ

def divide : Digits → Digits → QR
  | [],_ => ⟨[],[],1⟩
  | i::a,b =>
    let z := divide a b
    let d := i::z.residue
    let u := subtract d b
    let k := z.steps+columns d b+4*d.length+4
    if u.2 then ⟨false::z.quotient,store d,k⟩ else ⟨true::z.quotient,u.1,k⟩

structure Invariant (x y : ℕ) (z : QR) : Prop where
  eq : x = read z.residue + y*read z.quotient
  lt : read z.residue < y
  packed : Canonical z.residue

theorem division_step (e : 0 < read b) (a : Digits) :
    Invariant (read a) (read b) (divide a b) := by
  induction a with
  | nil => exact ⟨by simp [read,divide],e,Or.inl rfl⟩
  | cons i a ih =>
    have ha := ih.eq
    have hb := ih.lt
    have hi := bit_le i
    obtain ⟨h,j⟩ := subtract_spec (i::(divide a b).residue) b
    rw [divide]
    split
    · rename_i u
      refine ⟨?_,?_,canonical _⟩
      · simp only [read_store,read,Bool.toNat_false,ha]
        ring
      simp only [read_store]
      exact j.mp u
    rename_i u
    have d := not_lt.mp (mt j.mpr u)
    have t := h.1
    rw [read] at d t
    refine ⟨?_,?_,h.2⟩
    · simp only [read,Bool.toNat_true,ha]
      rw [mul_add,mul_add (read b),mul_one]
      rw [show read b*(2*read (divide a b).quotient) =
        2*(read b*read (divide a b).quotient) by ring]
      omega
    dsimp only
    omega

theorem divide_spec (e : 0 < read b) (a : Digits) :
    read (divide a b).quotient = read a / read b ∧
    read (divide a b).residue = read a % read b := by
  have t := division_step e a
  have d := t.lt
  rw [t.eq,Nat.add_mul_div_left _ _ e,Nat.div_eq_of_lt d,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt d]
  exact ⟨rfl,rfl⟩

theorem divide_cost (e : 0 < read b) (a : Digits) :
    (divide a b).steps ≤ 1+a.length*(32*(b.length+2)) := by
  induction a with
  | nil => exact Nat.le_add_right _ _
  | cons i a ih =>
    have f := division_step e a
    have d := f.packed.bound (f.lt.trans (fits b))
    rw [List.length_cons,Nat.succ_mul a.length,divide]
    split <;> simp only [columns,List.length_cons] <;> omega

end SU8.IndexBits
