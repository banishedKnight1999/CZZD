import SU8.BitNetwork

/-! Finite Boolean programs. A gate is a four-bit truth table and two addresses. The
array index of its result is the current clock. -/
open SU8.BitNetwork
namespace SU8.Net
set_option maxHeartbeats 850000
variable {P I : Type}
inductive Pin (P : Type)
  | port (p : P)
  | lit (b : Bool)
  | loc (j : ℕ)

def Pin.ok (n : ℕ) : Pin P → Prop
  | .loc j => j < n
  | _ => True

def Pin.read (u : P → Bool) (s : Array Bool) : Pin P → Bool
  | .port p => u p
  | .lit b => b
  | .loc j => s[j]?.getD false

theorem Pin.stable {n : ℕ} {p : Pin P} (h : p.ok n) (u : P → Bool) (s : Array Bool)
    (e : s.size = n) (b : Bool) : Pin.read u (s.push b) p = Pin.read u s p := by
  cases p with
  | port | lit => rfl
  | loc j =>
    have hj : j < s.size := e.symm ▸ h
    simp [Pin.read,Array.getElem?_push,hj,hj.ne]

structure Table where
  ff : Bool
  ft : Bool
  tf : Bool
  tt : Bool

def Table.apply (t : Table) (x y : Bool) : Bool :=
  if x then if y then t.tt else t.tf else if y then t.ft else t.ff

def truth (f : Bool → Bool → Bool) : Table :=
  ⟨f false false,f false true,f true false,f true true⟩

theorem truth_eval (f : Bool → Bool → Bool) (x y : Bool) :
    (truth f).apply x y = f x y := by cases x <;> cases y <;> rfl

structure Cell (P : Type) where
  x : Pin P
  y : Pin P
  op : Table

abbrev Tape (P : Type) := List (Cell P)

def Cell.step (u : P → Bool) (s : Array Bool) (c : Cell P) :=
  s.push (c.op.apply (c.x.read u s) (c.y.read u s))

def eval (u : P → Bool) (t : Tape P) : Array Bool :=
  t.reverse.foldl (Cell.step u) #[]

theorem eval_cons (u : P → Bool) (c : Cell P) (t : Tape P) :
    eval u (c::t) = Cell.step u (eval u t) c := by
  simp [eval]

theorem clock (u : P → Bool) (t : Tape P) : (eval u t).size = t.length := by
  induction t with
  | nil => rfl
  | cons c t ih => simp [eval_cons,Cell.step,ih]

def safe : Tape P → Prop
  | [] => True
  | c::t => c.x.ok t.length ∧ c.y.ok t.length ∧ safe t

structure Machine (P : Type) where
  tape : Tape P
  message : List (Pin P)
  report : List (Pin P)

def Machine.valid (m : Machine P) : Prop :=
  safe m.tape ∧ (∀ a ∈ m.message, a.ok m.tape.length) ∧
    (∀ a ∈ m.report, a.ok m.tape.length)

def Machine.exec (m : Machine P) (u : P → Bool) : List Bool × List Bool :=
  let s := eval u m.tape
  (m.message.map (Pin.read u s),m.report.map (Pin.read u s))

def Machine.ticks (m : Machine P) := m.tape.length + m.message.length + m.report.length

end SU8.Net
