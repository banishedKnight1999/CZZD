import SU8.UniqueDigits
import SU8.TreeColumn

/-! An immutable binary trie maps low-bit-first addresses to pointers. An update
preserves the entry at every different address, including shorter prefixes. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def child (i : Bool) (x : Data) := if i then x.right.right else x.right.left

def fork (i : Bool) (x y : Data) :=
  if i then Data.node x.left (.node x.right.left y) else Data.node x.left (.node y x.right.right)

def get : Word → Data → Data
  | [],a => a.left
  | i::s,a => get s (child i a)

def put (d : Data) : Word → Data → Data
  | [],a => .node d a.right
  | i::s,a => fork i a (put d s (child i a))

theorem get_nil (s : Word) : get s .nil = .nil := by
  induction s with
  | nil => rfl
  | cons i s h => cases i <;> exact h

theorem get_put (d a : Data) (s t : Word) :
    get t (put d s a) = if t = s then d else get t a := by
  induction s generalizing t a with
  | nil =>
    cases t with
    | nil => rfl
    | cons i t => cases i <;> rfl
  | cons i s ih =>
    cases t with
    | nil => cases i <;> rfl
    | cons o t =>
      cases i <;> cases o <;> simp [put,get,child,fork,Data.left,Data.right,ih]

def lookup (a : Data) (j : ℕ) := get (code j) a
def write (a : Data) (j : ℕ) (b : Data) := put b (code j) a

theorem lookup_write (a b : Data) (j n : ℕ) :
    lookup (write a j b) n = if n = j then b else lookup a n := by
  have e : code n = code j ↔ n = j :=
    ⟨fun h => (code_read n).symm.trans ((congrArg IndexBits.read h).trans (code_read j)),
      congrArg code⟩
  simp only [lookup,write,get_put,e]

def go (i : Bool) := seq right (if i then right else left)

theorem go_exec (a : Data) (i : Bool) :
    Exec Γ (go i) a (child i a) 3 := by
  cases i
  · exact Exec.right.seq .left
  · exact Exec.right.seq .right

def descend := pick (seq left left) fun i => seq right (go i)

theorem descend_exec (a : Data) (i : Bool) (s : Word) :
    Exec Γ descend (.node (string (i::s)) a) (child i a) 9 := by
  unfold descend
  exact Exec.fst.first.pick (i := i) (f := fun k => seq right (go k)) (go_exec a i).toRight

def search := recur (branch left (seq (pair (seq left right) descend) call) (seq right left))

theorem search_exec (a : Data) (s : Word) :
    Exec Γ search (.node (string s) a) (get s a) (20*s.length+8) := by
  induction s generalizing a with
  | nil => exact (Exec.fst.no (Exec.snd.seq Exec.left)).recur.pad (by decide)
  | cons i s ih =>
    rw [List.length_cons]
    exact (Exec.fst.yes ((Exec.fst.second.pair (descend_exec a i s)).seq
      (ih (child i a)).call)).recur.pad (by omega)

theorem lookup_exec (a : Data) (j : ℕ) :
    Exec Γ search (.node (number j) a) (lookup a j) (20*Generator.width j+8) :=
  (search_exec _ _).pad (by have := code_short j;omega)

end SU8.RAM
