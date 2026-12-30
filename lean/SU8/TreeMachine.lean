import SU8.NaturalBits

/-! A finite program for bit and pointer operations. The only data constructors are
a null pointer and a pair. Calls use lexical scope and contain no external
functions. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

inductive Data where
  | nil
  | node (head tail : Data)

def Data.left : Data → Data
  | .nil => .nil
  | .node x _ => x

def Data.right : Data → Data
  | .nil => .nil
  | .node _ y => y

inductive Cmd where
  | src
  | nil
  | left
  | right
  | pair (a b : Cmd)
  | seq (a b : Cmd)
  | branch (test yes no : Cmd)
  | recur (body : Cmd)
  | call
  | up (a : Cmd)

/-- Each constructor counts a single instruction in addition to
the exact costs of the subcomputations that execute. -/
inductive Run : List Cmd → Cmd → Data → Data → ℕ → Prop where
  | src : Run Γ .src a a 1
  | nil : Run Γ .nil a .nil 1
  | left : Run Γ .left a a.left 1
  | right : Run Γ .right a a.right 1
  | pair : Run Γ p a b m → Run Γ q a c n → Run Γ (.pair p q) a (.node b c) (m+n+1)
  | seq : Run Γ p a b m → Run Γ q b c n → Run Γ (.seq p q) a c (m+n+1)
  | yes : Run Γ p a (.node b c) m → Run Γ q a d n → Run Γ (.branch p q r) a d (m+n+1)
  | no : Run Γ p a .nil m → Run Γ r a d n → Run Γ (.branch p q r) a d (m+n+1)
  | recur : Run (p::Γ) p a b m → Run Γ (.recur p) a b (m+1)
  | call : Run (p::Γ) p a b m → Run (p::Γ) .call a b (m+1)
  | up : Run Γ p a b m → Run (q::Γ) (.up p) a b (m+1)

def Exec (Γ : List Cmd) (p : Cmd) (a b : Data) (m : ℕ) :=
  ∃ k, Run Γ p a b k ∧ k ≤ m

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

theorem Run.bound (v : Run Γ p a b m) : Exec Γ p a b m := ⟨m,v,le_rfl⟩

theorem Exec.pad (v : Exec Γ p a b m) (e : m ≤ n) : Exec Γ p a b n := by
  obtain ⟨k,h,t⟩ := v
  exact ⟨k,h,t.trans e⟩

theorem Exec.src : Exec Γ .src a a 1 := Run.src.bound
theorem Exec.nil : Exec Γ .nil a .nil 1 := Run.nil.bound
theorem Exec.left : Exec Γ .left a a.left 1 := Run.left.bound
theorem Exec.right : Exec Γ .right a a.right 1 := Run.right.bound

theorem Exec.pair (x : Exec Γ p a b m) (y : Exec Γ q a c n) :
    Exec Γ (.pair p q) a (.node b c) (m+n+1) := by
  obtain ⟨_,u,t⟩ := x
  obtain ⟨_,v,e⟩ := y
  exact ⟨_,u.pair v,by omega⟩

theorem Exec.seq (x : Exec Γ p a b m) (y : Exec Γ q b c n) :
    Exec Γ (.seq p q) a c (m+n+1) := by
  obtain ⟨_,u,t⟩ := x
  obtain ⟨_,v,e⟩ := y
  exact ⟨_,u.seq v,by omega⟩

theorem Exec.yes (x : Exec Γ p a (.node b c) m) (y : Exec Γ q a d n) :
    Exec Γ (.branch p q r) a d (m+n+1) := by
  obtain ⟨_,u,t⟩ := x
  obtain ⟨_,v,e⟩ := y
  exact ⟨_,u.yes v,by omega⟩

theorem Exec.no (x : Exec Γ p a .nil m) (y : Exec Γ r a d n) :
    Exec Γ (.branch p q r) a d (m+n+1) := by
  obtain ⟨_,u,t⟩ := x
  obtain ⟨_,v,e⟩ := y
  exact ⟨_,u.no v,by omega⟩

theorem Exec.recur (x : Exec (p::Γ) p a b m) : Exec Γ (.recur p) a b (m+1) := by
  obtain ⟨_,u,t⟩ := x
  exact ⟨_,u.recur,by omega⟩

theorem Exec.call (x : Exec Γ (.recur p) a b m) : Exec (p::Γ) .call a b m := by
  obtain ⟨_,u,t⟩ := x
  cases u with
  | recur v => exact ⟨_,v.call,t⟩

theorem Exec.up (x : Exec Γ p a b m) : Exec (q::Γ) (.up p) a b (m+1) := by
  obtain ⟨_,u,t⟩ := x
  exact ⟨_,u.up,by omega⟩

end SU8.RAM
