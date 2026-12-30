import SU8.IndexCode

/-! Public generator registers are little-endian strings. Canonicalization removes
high zeroes. Zero has the empty representation. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

abbrev Digits := List Bool

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def read : Digits → ℕ
  | [] => 0
  | b::t => b.toNat + 2*read t

theorem bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem fits (a : Digits) : read a < 2^a.length := by
  induction a with
  | nil => decide
  | cons b t ih =>
    rw [List.length_cons,pow_succ,read]
    have := bit_le b
    omega

theorem view (a : Digits) : (a.headD false).toNat + 2*read a.tail = read a := by
  cases a <;> rfl

def store : Digits → Digits
  | [] => []
  | b::t =>
    let d := store t
    if !b && d.isEmpty then [] else b::d

theorem read_store (a : Digits) : read (store a) = read a := by
  induction a with
  | nil => rfl
  | cons b t ih =>
    rw [store,read,← ih]
    cases b <;> cases store t <;> rfl

theorem store_short (a : Digits) : (store a).length ≤ a.length := by
  induction a with
  | nil => exact le_rfl
  | cons b t ih =>
    rw [store,List.length_cons]
    split
    · exact Nat.zero_le _
    rw [List.length_cons];omega

def Canonical (a : Digits) := a = [] ∨ 2^(a.length-1) ≤ read a

theorem canonical (a : Digits) : Canonical (store a) := by
  induction a with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    rw [store]
    rcases ih with e|e
    · rw [e];cases b
      · exact Or.inl rfl
      · exact Or.inr (by decide)
    have h : 1 ≤ (store t).length := by
      by_contra! q
      have eq : store t = [] := List.length_eq_zero_iff.mp (by omega)
      rw [eq,read] at e
      have p := Nat.two_pow_pos (([] : Digits).length-1)
      omega
    split
    · exact Or.inl rfl
    right
    rw [List.length_cons,Nat.add_sub_cancel,read]
    have u := Nat.mul_le_mul_right 2 e
    rw [← pow_succ,Nat.sub_add_cancel h] at u
    omega

end SU8.IndexBits
