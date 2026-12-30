import SU8.PointerExecution

/-! Fixed control fragments for projections, selection, sharing and literal bits.
The bounds count null tests, pairs and sequencing instructions. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd

theorem Exec.fst : Exec Γ .left (.node a b) a 1 := .left
theorem Exec.snd : Exec Γ .right (.node a b) b 1 := .right

theorem Exec.first (u : Exec Γ p a (.node b c) m) :
    Exec Γ (.seq p .left) a b (m+2) := u.seq .fst

theorem Exec.second (u : Exec Γ p a (.node b c) m) :
    Exec Γ (.seq p .right) a c (m+2) := u.seq .snd

theorem Exec.toLeft (u : Exec Γ p a b m) :
    Exec Γ (.seq .left p) (.node a c) b (m+2) :=
  (Exec.fst.seq u).pad (by omega)

theorem Exec.toRight (u : Exec Γ p a b m) :
    Exec Γ (.seq .right p) (.node c a) b (m+2) :=
  (Exec.snd.seq u).pad (by omega)

def share (p q : Cmd) := seq (pair p src) q

theorem Exec.share (u : Exec Γ p a b m) (v : Exec Γ q (.node b a) c n) :
    Exec Γ (RAM.share p q) a c (m+n+3) := ((u.pair .src).seq v).pad (by omega)

def lit (i : Bool) : Cmd := if i then pair nil nil else nil

theorem Exec.lit (i : Bool) : Exec Γ (RAM.lit i) a (digit i) 3 := by
  cases i
  · exact Exec.nil.pad (by decide)
  · exact Exec.nil.pair .nil

theorem Exec.test {i : Bool} (e : Exec Γ p a (digit i) m)
    (v : Exec Γ (if i then q else r) a b n) :
    Exec Γ (.branch p q r) a b (m+n+1) := by
  cases i
  · exact e.no v
  · exact e.yes v

theorem Exec.branch {i : Bool} (e : Exec Γ p a (digit i) m)
    (u : Exec Γ q a b n) (v : Exec Γ r a c k) :
    Exec Γ (.branch p q r) a (if i then b else c) (m+max n k+1) := by
  apply e.test
  cases i
  · exact v.pad (le_max_right _ _)
  · exact u.pad (le_max_left _ _)

theorem Exec.nonempty {s : Word} (e : Exec Γ p a (string s) m)
    (u : Exec Γ q a b n) (v : Exec Γ r a b k) :
    Exec Γ (.branch p q r) a b (m+max n k+1) := by
  cases s
  · exact e.no (v.pad (le_max_right _ _))
  · exact e.yes (u.pad (le_max_left _ _))

def literal : Word → Cmd
  | [] => nil
  | i::a => pair (lit i) (literal a)

theorem literal_exec (s : Word) : Exec Γ (literal s) a (string s) (4*s.length+1) := by
  induction s with
  | nil => exact Exec.nil
  | cons i s ih =>
    rw [List.length_cons]
    exact ((Exec.lit i).pair ih).pad (by omega)

theorem word_head (s : Word) : Exec Γ .left (string s) (digit (s.headD false)) 1 := by
  cases s <;> exact .left

theorem word_tail (s : Word) : Exec Γ .right (string s) (string s.tail) 1 := by
  cases s <;> exact .right

end SU8.RAM
