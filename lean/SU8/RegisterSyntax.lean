import SU8.Netlist
import SU8.Prices

/-! One finite register expression works for all public sizes. A loop body can read
its iteration number and the two registers from the preceding iteration. -/
namespace SU8.Program
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

variable {P Q : Type}
structure Limits where
  n : ℕ
  k : ℕ

def Limits.width (l : Limits) := l.k*l.n
def Limits.count (l : Limits) := l.k*Division.rounds l.n
def Limits.clip (l : Limits) (x : ℕ) := x % 2^l.width

inductive Op
  | plus
  | sub
  | mul
  | div
  | gcd
  | le
  | table (t : Net.Table)
  | exp
  | log

def Op.act (op : Op) (x y : ℕ) : ℕ :=
  match op with
  | .plus => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .gcd => Nat.gcd x y
  | .le => (decide (x ≤ y)).toNat
  | .table t => (t.apply (x==1) (y==1)).toNat
  | .exp => 2^x
  | .log => Nat.log 2 x

def Op.apply (l : Limits) (op : Op) (x y : ℕ) : ℕ :=
  match op with
  | .exp => if x < l.width then 2^x else 0
  | _ => l.clip (op.act x y)

inductive Frame (P : Type)
  | source (p : P)
  | index
  | first
  | second

def frame (r : P → ℕ) (j : ℕ) (s : ℕ × ℕ) : Frame P → ℕ
  | .source p => r p
  | .index => j
  | .first => s.1
  | .second => s.2

inductive Tree : Type → Type 1 where
  | lit {P : Type} (x : ℕ) : Tree P
  | load {P : Type} (p : P) : Tree P
  | size {P : Type} : Tree P
  | bin {P : Type} (op : Op) (x y : Tree P) : Tree P
  | mux {P : Type} (c x y : Tree P) : Tree P
  | repeat {P : Type} (second : Bool) (count x y : Tree P) (f g : Tree (Frame P)) : Tree P

def steps (f g : ℕ → ℕ × ℕ → ℕ) (a : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => a
  | j+1 =>
    let t := steps f g a j
    (f j t,g j t)

def Tree.eval (l : Limits) {P : Type} (r : P → ℕ) : Tree P → ℕ
  | .lit x => l.clip x
  | .load p => l.clip (r p)
  | .size => l.clip l.n
  | .bin o a b => o.apply l (a.eval l r) (b.eval l r)
  | .mux c a b => if c.eval l r = 1 then a.eval l r else b.eval l r
  | .repeat v m a b f g =>
    let z := steps (fun j u => f.eval l (frame r j u)) (fun j u => g.eval l (frame r j u))
      (a.eval l r,b.eval l r) (min (m.eval l r) l.count)
    if v then z.2 else z.1

end SU8.Program
