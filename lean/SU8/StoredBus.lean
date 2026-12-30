import SU8.RowBits

/-! Each bus occupies a bounded number of rows. The bounds on the row length and the
number of rows are independent. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

def Shows (B : ℕ) (a : Data) (n : ℕ) :=
  ∃ w : Word, w.length ≤ B ∧ IndexBits.read w = n ∧ row w = a

def Stored (B N : ℕ) (a : Data) (f : Bus) :=
  ∃ s : List Data, s.length ≤ N ∧ vector s = a ∧ ∀ j, Shows B (slot s j) (f j)

theorem Shows.zero : Shows B .nil 0 := ⟨[],Nat.zero_le _,rfl,rfl⟩

theorem Stored.empty : Stored B 0 .nil (fun _ => 0) :=
  ⟨[],le_rfl,rfl,fun _ => Shows.zero⟩

theorem Stored.pad (h : Stored B N a f) (e : N ≤ L) : Stored B L a f := by
  obtain ⟨s,h,u,v⟩ := h
  exact ⟨s,h.trans e,u,v⟩

theorem Stored.single (h : Shows B a n) : Stored B 1 (vector [a]) (Board.pack n) := by
  refine ⟨[a],le_rfl,rfl,?_⟩
  intro j
  cases j with
  | zero => exact h
  | succ k => rw [Board.pack,if_neg k.succ_ne_zero];exact Shows.zero

theorem slot_left (s t : List Data) (h : j < s.length) :
    slot (s++t) j = slot s j := by rw [slot,slot,List.getElem?_append_left h]

theorem slot_right (s t : List Data) (h : s.length ≤ j) :
    slot (s++t) j = slot t (j-s.length) := by rw [slot,slot,List.getElem?_append_right h]

theorem Stored.merge (h : Stored B N a f) (e : Stored B L b g) (hN : N ≤ B) (hL : n+L ≤ B) :
    ∃ c, Exec Γ mergeRows (.node (number n) (.node a b)) c (5000*width B*(n+1)) ∧
      Stored B (n+L) c (Board.merge n f g) := by
  obtain ⟨s,hs,rfl,hs'⟩ := h
  obtain ⟨t,ht,rfl,ht'⟩ := e
  refine ⟨_,mergeRows_exec s t (hs.trans hN) (le_trans (Nat.add_le_add_left ht n) hL),
    span s n 0 ++ t,by rw [List.length_append,span_length];omega,rfl,?_⟩
  intro j
  rw [Board.merge]
  split
  · rename_i hj
    rw [slot_left _ _ (by rw [span_length];exact hj),span_get _ _ hj,zero_add]
    exact hs' j
  · rename_i hj
    rw [slot_right _ _ (by rw [span_length];omega),span_length]
    exact ht' _

theorem Stored.fetch (h : Stored B B a f) (j : ℕ) :
    ∃ b, Exec Γ readSlot (.node (number j) a) b (400*(width j+width B+4)) ∧
      Shows B b (f j) := by
  obtain ⟨s,hs,rfl,h⟩ := h
  exact ⟨_,(readSlot_exec s j).pad (by have := width_mono hs;omega),h j⟩

theorem Shows.slice (h : Shows B a x) (j : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.slice (.node (number n) (.node (number j) a))
      (string (bits n (x/2^j))) (18000*width B*(n+1)+200*width j) := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  exact slice_bits w j hw hn

end SU8.RAM
