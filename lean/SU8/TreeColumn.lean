import SU8.TreeStrings
import SU8.ColumnBorrow

/-! A column contains two unread suffixes and one bit. The truth table is compiled
into three binary tests. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def pick (z : Cmd) (f : Bool → Cmd) := branch z (f true) (f false)

theorem Exec.pick {f : Bool → Cmd} (e : Exec Γ p a (RAM.digit i) m)
    (v : Exec Γ (f i) a b n) :
    Exec Γ (RAM.pick p f) a b (m+n+1) := by
  cases i
  · exact e.no v
  · exact e.yes v

abbrev Truth := Bool → Bool → Bool → Bool

def logic (p q r : Cmd) (f : Truth) : Cmd :=
  pick p fun x => pick q fun y => pick r fun z => lit (f x y z)

theorem logic_exec {l : Bool} (f : Truth) (e : Exec Γ p a (RAM.digit i) m)
    (v : Exec Γ q a (RAM.digit o) n) (u : Exec Γ r a (RAM.digit l) j) :
    Exec Γ (logic p q r f) a (RAM.digit (f i o l)) (m+n+j+6) := by
  apply Exec.pad (m := m+(n+(j+3+1)+1)+1)
  · unfold logic
    apply e.pick
    apply v.pick
    apply u.pick
    exact .lit _
  · omega

def words (s t : Word) := Data.node (string s) (string t)
def column (s t : Word) (i : Bool) := Data.node (words s t) (RAM.digit i)

def rowOp (f : Truth) : Cmd :=
  logic (seq (seq left left) left) (seq (seq left right) left) right f

theorem rowOp_exec (f : Truth) (s t : Word) (i : Bool) :
    Exec Γ (rowOp f) (column s t i)
      (RAM.digit (f (s.headD false) (t.headD false) i)) 17 :=
  logic_exec f (Exec.fst.first.seq (word_head s)) (Exec.fst.second.seq (word_head t)) .snd

def tails := pair (seq (seq left left) right) (seq (seq left right) right)
def next (f : Truth) := pair tails (rowOp f)

theorem next_exec (f : Truth) (s t : Word) (i : Bool) :
    Exec Γ (next f) (column s t i)
      (column s.tail t.tail (f (s.headD false) (t.headD false) i)) 29 :=
  ((Exec.fst.first.seq (word_tail s)).pair
    (Exec.fst.second.seq (word_tail t))).pair (rowOp_exec _ _ _ _)

def active : Cmd := branch (seq left left) (lit true) (branch (seq left right) (lit true) nil)

theorem active_exec (s t : Word) (i : Bool) :
    Exec Γ active (column s t i) (RAM.digit (decide (0 < max s.length t.length))) 12 := by
  cases s with
  | nil =>
    cases t with
    | nil => exact (Exec.fst.first.no (Exec.fst.second.no Exec.nil)).pad (by decide)
    | cons j v =>
      rw [show decide (0 < max ([]:Word).length (j::v).length) = true by simp]
      exact (Exec.fst.first.no (Exec.fst.second.yes (Exec.lit true))).pad (by decide)
  | cons j v =>
    rw [show decide (0 < max (j::v).length t.length) = true by simp]
    exact (Exec.fst.first.yes (Exec.lit true)).pad (by decide)

theorem tail_width (s t : Word) (h : max s.length t.length = n+1) :
    max s.tail.length t.tail.length = n := by simp only [List.length_tail];omega

end SU8.RAM
