import SU8.BitWrite

/-! Every earlier node remains readable after allocation. The null address and every
unallocated address contain blank cells. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

open RAM (Heap Holds Keeps Data Cmd)
variable {heap nxt : Heap} {A C : Data} {l h e : ℕ}
structure Models (heap : Heap) (u : Memory) : Prop where
  left : ∀ l, l ≤ heap.size → Reads u (code l) false 0 (code (RAM.fetch heap l).1)
  right : ∀ l, l ≤ heap.size → Reads u (code l) true 0 (code (RAM.fetch heap l).2)
  fresh : ∀ l, heap.size < l → ∀ side, Reads u (code l) side 0 []

theorem Models.empty : Models #[] blank := by
  constructor
  · intro l hl
    have : l = 0 := by simpa using hl
    rw [this,RAM.fetch,RAM.code_zero]
    intro j;rfl
  · intro l hl
    have : l = 0 := by simpa using hl
    rw [this,RAM.fetch,RAM.code_zero]
    intro j;rfl
  intro _ _ _ _;rfl

theorem code_ne (e : m ≠ n) : code m ≠ code n := by
  intro h
  exact e ((RAM.code_read m).symm.trans ((congrArg IndexBits.read h).trans (RAM.code_read n)))

theorem same_fetch (a : ℕ × ℕ) (e : n ≤ heap.size) :
    RAM.fetch (heap.push a) n = RAM.fetch heap n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [RAM.fetch,RAM.fetch,Array.getElem?_push_lt (show n < heap.size from e),
      Array.getElem?_eq_getElem (show n < heap.size from e)]

theorem last_fetch (a : ℕ × ℕ) (heap : Heap) : RAM.fetch (heap.push a) (heap.size+1) = a := by
  simp [RAM.fetch]

def allocMem (u : Memory) (n l h : ℕ) := link u (code (n+1)) (code l) (code h)

theorem Models.push (h : Models heap u) (x y : ℕ) :
    Models (heap.push (x,y)) (allocMem u heap.size x y) := by
  constructor
  · intro l e
    rw [Array.size_push] at e
    rcases lt_or_eq_of_le e with e|e
    · rw [same_fetch _ (by omega)]
      intro j
      rw [allocMem,linked_other (code_ne (by omega)),h.left l (by omega)]
    rw [e,last_fetch]
    exact linked_left (h.fresh _ (Nat.lt_succ_self _) _)
  · intro l e
    rw [Array.size_push] at e
    rcases lt_or_eq_of_le e with e|e
    · rw [same_fetch _ (by omega)]
      intro j
      rw [allocMem,linked_other (code_ne (by omega)),h.right l (by omega)]
    rw [e,last_fetch]
    exact linked_right (h.fresh _ (Nat.lt_succ_self _) _)
  intro l e side j
  rw [Array.size_push] at e
  rw [allocMem,linked_other (code_ne (by omega)),h.fresh _ (by omega)]

end SU8.BitRAM
