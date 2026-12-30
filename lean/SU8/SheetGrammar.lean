import SU8.WideIndex

/-! A finite grammar generates the word circuit from the sizes alone. A recursive
call can only use the previous level. Each loop index and all instruction arguments
contribute to the cost. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
inductive Tag
  | copy | lit | up | plus | minus | cmp | choose | lut (t : Net.Table)

def Tag.op (n i j : ℕ) : Tag → UnitOp
  | .copy => .copy i j n
  | .lit => .lit n i
  | .up => .up n i
  | .plus => .plus n
  | .minus => .minus n
  | .cmp => .cmp n
  | .choose => .choose n
  | .lut t => .lut t

structure Built where
  output : Sheet
  time : ℕ

def Built.extra (b : Built) (c : ℕ) : Built := ⟨b.output,b.time+c⟩

def Built.cat (n : ℕ) (l r : Built) (c : ℕ) : Built :=
  ⟨.cat n l.output r.output,l.time+r.time+c⟩

def Built.pipe (l r : Built) : Built :=
  ⟨.pipe l.output r.output,l.time+r.time+1⟩

def vacant : ℕ → Built := fun _ => ⟨.empty,1⟩

def batch (t : ℕ → Built) : ℕ → ℕ → Built
  | 0, _ => ⟨.empty,1⟩
  | n+1, i => Built.cat 1 (t i) (batch t n (i+1)) (width n + width i + 4)

def descend (base : ℕ → Built) (step : ℕ → ℕ → (ℕ → Built) → Built) : ℕ → ℕ → Built
  | 0, x => (base x).extra 1
  | j+1, x => (step j x (descend base step j)).extra (width j+2)

def push (r : K → ℕ) (v : ℕ) : Option K → ℕ
  | none => v
  | some p => r p

inductive Pattern : Type → Type 1
  | empty {K} : Pattern K
  | atom {K} (op : Tag) (n i j : Ix K) : Pattern K
  | cat {K} (n : Ix K) (a b : Pattern K) : Pattern K
  | pipe {K} (a b : Pattern K) : Pattern K
  | branch {K} (x y : Ix K) (a b : Pattern K) : Pattern K
  | many {K} (n : Ix K) (a : Pattern (Option K)) : Pattern K
  | again {K} (x : Ix K) : Pattern K
  | outer {K} (a : Pattern K) : Pattern (Option K)
  | loop {K} (n x : Ix K) (a : Pattern (Option K))
      (b : Pattern (Option (Option K))) : Pattern K

def Pattern.run {K : Type} (r : K → ℕ) (prev : ℕ → Built) : Pattern K → Built
  | .empty => ⟨.empty,1⟩
  | .atom o n i j =>
    ⟨.unit (o.op (n.eval r) (i.eval r) (j.eval r)), n.cost r + i.cost r + j.cost r + 1⟩
  | .cat n a b => Built.cat (n.eval r) (a.run r prev) (b.run r prev) (n.cost r+1)
  | .pipe a b => Built.pipe (a.run r prev) (b.run r prev)
  | .branch x y a b =>
    (if x.eval r < y.eval r then a.run r prev else b.run r prev).extra
      (2*(x.cost r+y.cost r)+1)
  | .many n a =>
    (batch (fun j => a.run (push r j) prev) (n.eval r) 0).extra (n.cost r+1)
  | .again x => (prev (x.eval r)).extra (x.cost r+1)
  | .outer a => (a.run (fun j => r (some j)) prev).extra 1
  | .loop n x a b =>
    (descend (fun k => a.run (push r k) vacant)
      (fun j k q => b.run (push (push r k) j) q) (n.eval r) (x.eval r)).extra
       (n.cost r+x.cost r+1)

attribute [local simp] Tag.op Pattern.run batch descend

end SU8.Generator
