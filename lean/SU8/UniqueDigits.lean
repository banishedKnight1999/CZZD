import SU8.TreeStrings
import SU8.IndexExpressions

/-! Canonical low-bit-first digits are determined by the value. The tree
representing a natural number has no high zeroes. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

open SU8.Generator

theorem read_inj (h : s.length = t.length) (e : IndexBits.read s = IndexBits.read t) : s = t := by
  induction s generalizing t with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons i s ih =>
    cases t with
    | nil => simp at h
    | cons o t =>
      simp only [IndexBits.read] at e
      have l := bit_le i
      have r := bit_le o
      have eq : i.toNat = o.toNat := by omega
      have v : i = o := by cases i <;> cases o <;> simp at eq ⊢
      rw [v,ih (Nat.succ.inj h) (by omega)]

theorem canonical_code (h : IndexBits.Holds n s) : s = code n := by
  have d := code_spec n
  have e := h.1.trans d.1.symm
  apply read_inj _ e
  have l := h.2.bound (by rw [e];exact fits (code n))
  exact le_antisymm l (d.2.bound (by rw [← e];exact fits s))

def number (n : ℕ) := string (code n)

theorem data_eq (h : IndexBits.Holds n s) : string s = number n := by
  rw [canonical_code h];rfl

theorem code_zero : code 0 = [] := (canonical_code (s := []) ⟨rfl,Or.inl rfl⟩).symm
theorem code_one : code 1 = [true] := (canonical_code (s := [true]) ⟨rfl,Or.inr (by decide)⟩).symm

theorem number_zero : number 0 = .nil := by rw [number,code_zero];rfl
theorem number_one : number 1 = string [true] := by rw [number,code_one]
theorem code_read (n : ℕ) : IndexBits.read (code n) = n := (code_spec n).1
theorem code_short (n : ℕ) : (code n).length ≤ width n := (code_spec n).short
theorem code_nonempty (h : n ≠ 0) : code n ≠ [] := by
  intro e
  exact h ((code_read _).symm.trans (by rw [e,IndexBits.read]))

theorem number_pos (h : n ≠ 0) : ∃ a b, number n = .node a b := by
  rw [number]
  cases e : code n with
  | nil => exact (code_nonempty h e).elim
  | cons i t => exact ⟨_,_,rfl⟩

theorem number_lit (n : ℕ) : Exec Γ (literal (code n)) a (number n) (4*width n+1) :=
  (literal_exec _).pad (by have := code_short n;omega)

end SU8.RAM
