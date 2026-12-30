import SU8.VectorMerge

/-! A slice of a stored word has the low bits of its shifted value. Short rows are
padded with zeroes, including the empty row. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Serial (bits bits_length)
open Board (cut)

def row (s : Word) := vector (s.map digit)

theorem linear_digit (w : Word) : linear (w.map digit) = string w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (Data.node (digit i)) ih

theorem slot_index (s : List Data) (j : ℕ) (h : j < s.length) : slot s j = s[j] := by
  rw [slot,List.getElem?_eq_getElem h];rfl

theorem slots_equal (e : s.length = t.length) (a : ∀ j, j < s.length → slot s j = slot t j) :
    s = t := List.ext_getElem e (fun i hi h => by rw [← slot_index _ _ hi,← slot_index _ _ h,a i hi])

theorem slot_digit (w : Word) (j : ℕ) :
    slot (w.map digit) j = digit ((IndexBits.read w).testBit j) := by
  induction w generalizing j with
  | nil => simp [IndexBits.read,slot,digit]
  | cons i w ih =>
    cases j with
    | zero =>
      have a : (IndexBits.read (i::w)).testBit 0 = i := by
        rw [IndexBits.read,Nat.testBit_zero]
        cases i <;> simp
      rw [a];rfl
    | succ j =>
      change slot (w.map digit) j = _
      have e : IndexBits.read (i::w) / 2 = IndexBits.read w := by rw [IndexBits.read];have := IndexBits.bit_le i;omega
      rw [Nat.testBit_succ,e,ih]

theorem bits_cut (n x : ℕ) : bits n (cut n x) = bits n x := by
  apply List.ext_getElem (by rw [bits_length,bits_length])
  intro i h _
  rw [bits_length] at h
  simp [bits,cut,Nat.testBit_mod_two_pow,h]

theorem read_bits (n x : ℕ) : IndexBits.read (bits n x) = cut n x := by
  rw [← bits_cut n x,IndexBits.read_reverse]
  exact WireFormat.unsigned_binary n _ (Nat.mod_lt _ (by positivity))

theorem span_bits (w : Word) (n j : ℕ) :
    span (w.map digit) n j = (bits n (IndexBits.read w / 2^j)).map digit := by
  apply slots_equal (by rw [span_length,List.length_map,bits_length])
  intro i hi
  rw [span_length] at hi
  rw [span_get _ _ hi,slot_digit,slot_index _ _ (by rw [List.length_map,bits_length];exact hi)]
  simp only [List.getElem_map,bits,List.getElem_ofFn,Nat.testBit_div_two_pow,add_comm j i]

theorem row_exec (w : Word) : Exec Γ beginVector (string w) (row w)
    (512*(width w.length+1)*w.length+4) := by
  have e := build_exec (Γ:=Γ) (w.map digit)
  rw [List.length_map] at e
  rw [← linear_digit w]
  exact e

theorem slice_bits (w : Word) (j : ℕ) {B : ℕ} (hw : w.length ≤ B) (hn : n ≤ B) :
    Exec Γ slice (.node (number n) (.node (number j) (row w)))
      (string (bits n (IndexBits.read w/2^j))) (18000*width B*(n+1)+200*width j) := by
  have e := slice_exec (Γ:=Γ) (w.map digit) j (by rw [List.length_map];exact hw : _ ≤ B) hn
  rw [span_bits,linear_digit] at e
  exact e

end SU8.RAM
