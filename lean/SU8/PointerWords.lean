import SU8.TreeSimulation

/-! A stream is a linked list with one cell per bit. Both output lists are recovered
by following decreasing addresses. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

abbrev Word := List Bool

def digit (i : Bool) : Data := if i then .node .nil .nil else .nil

def string : Word → Data
  | [] => .nil
  | i::a => .node (digit i) (string a)

def load : Word → Heap × ℕ
  | [] => (#[(0,0)],0)
  | i::a =>
    let (u,x) := load a
    (u.push (i.toNat,x),u.size+1)

theorem load_spec (w : Word) :
    (load w).1.size = w.length+1 ∧ Holds (load w).1 1 (digit true) ∧
      Holds (load w).1 (load w).2 (string w) := by
  induction w with
  | nil =>
    refine ⟨rfl,?_,.nil⟩
    exact Holds.node (i:=0) (x:=0) (y:=0) rfl .nil .nil le_rfl le_rfl
  | cons i w h =>
    have k : Holds (load w).1 i.toNat (digit i) := by
      cases i
      · exact .nil
      · exact h.2.1
    refine ⟨?_,h.2.1.keep (.push _ _),k.alloc h.2.2⟩
    simp [load,h.1]

def extract (u : Heap) : ℕ → ℕ → Word
  | 0,_ => []
  | n+1,x => if x = 0 then [] else
    let a := fetch u x
    decide (a.1 ≠ 0) :: extract u n a.2

variable {w : Word} {u : Heap} {x : ℕ}

theorem Holds.digit_val {i : Bool} (h : Holds u x (digit i)) : decide (x ≠ 0) = i := by
  cases i
  · simp [h.is_nil]
  · exact decide_eq_true h.nonzero

theorem Holds.extract (h : Holds u x (string w)) (e : x ≤ n) :
    RAM.extract u n x = w := by
  induction w generalizing n x with
  | nil =>
    have t := h.is_nil
    subst x
    cases n <;> rfl
  | cons i b ih =>
    rw [string] at h
    cases h with
    | @node k y z _ _ d a b _ hz =>
      cases n with
      | zero => omega
      | succ n =>
        simp only [RAM.extract,Nat.succ_ne_zero,if_false,fetch,d,Option.getD_some,
          a.digit_val,ih b (show z ≤ n by omega)]

def recover (u : Heap) (x : ℕ) : Word × Word :=
  let (b,c) := fetch u x
  (extract u u.size b,extract u u.size c)

theorem recover_spec {v : Word} (h : Holds u x (.node (string w) (string v))) :
    recover u x = (w,v) := by
  have l := h.fetch_left
  have r := h.fetch_right
  exact Prod.ext (l.extract l.bound) (r.extract r.bound)

end SU8.RAM
