import SU8.PointerHeap

/-! One transition fetches a single opcode, moves pointers, reads or appends at most
one heap cell and pushes at most two stack frames. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

inductive Frame where
  | start (env : List Cmd) (job : Cmd)
  | save (env : List Cmd) (second : Cmd) (input : ℕ)
  | link (first : ℕ)
  | test (env : List Cmd) (yes no : Cmd) (input : ℕ)

abbrev Stack := List Frame

structure State where
  heap : Heap
  result : ℕ
  stack : Stack

def step : State → State
  | ⟨u,x,[]⟩ => ⟨u,x,[]⟩
  | ⟨u,x,.start Γ p :: s⟩ =>
    match p with
    | .src => ⟨u,x,s⟩
    | .nil => ⟨u,0,s⟩
    | .left => ⟨u,(fetch u x).1,s⟩
    | .right => ⟨u,(fetch u x).2,s⟩
    | .pair p q => ⟨u,x,.start Γ p :: .save Γ q x :: s⟩
    | .seq p q => ⟨u,x,.start Γ p :: .start Γ q :: s⟩
    | .branch p q r => ⟨u,x,.start Γ p :: .test Γ q r x :: s⟩
    | .recur p => ⟨u,x,.start (p::Γ) p :: s⟩
    | .call => match Γ with
      | p::_ => ⟨u,x,.start Γ p :: s⟩
      | [] => ⟨u,0,[]⟩
    | .up p => ⟨u,x,.start Γ.tail p :: s⟩
  | ⟨u,y,.save Γ q x :: s⟩ => ⟨u,x,.start Γ q :: .link y :: s⟩
  | ⟨u,y,.link x :: s⟩ => ⟨u.push (x,y),u.size+1,s⟩
  | ⟨u,v,.test Γ p q x :: s⟩ => ⟨u,x,.start Γ (if v = 0 then q else p) :: s⟩

def advance : ℕ → State → State
  | 0,z => z
  | n+1,z => advance n (step z)

theorem advance_add (m n : ℕ) (z : State) :
    advance (m+n) z = advance n (advance m z) := by
  induction m generalizing z with
  | zero => simp [advance]
  | succ m ih => rw [Nat.succ_add,advance,advance,ih]

theorem advance_done (n : ℕ) (u : Heap) (x : ℕ) :
    advance n ⟨u,x,[]⟩ = ⟨u,x,[]⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def Within (x y : State) (t : ℕ) := ∃ k, advance k x = y ∧ k ≤ t

variable {x y z : State}

theorem Within.next (x : State) : Within x (step x) 1 := ⟨1,rfl,le_rfl⟩

theorem Within.then_step (h : Within (step x) y m) : Within x y (m+1) := by
  obtain ⟨i,v,e⟩ := h
  exact ⟨i+1,v,by omega⟩

theorem Within.trans (h : Within x y m) (e : Within y z n) : Within x z (m+n) := by
  obtain ⟨i,v,g⟩ := h
  obtain ⟨j,w,t⟩ := e
  exact ⟨i+j,by rw [advance_add,v,w],by omega⟩

theorem Within.pad (h : Within x y m) (e : m ≤ n) : Within x y n := by
  obtain ⟨i,v,k⟩ := h
  exact ⟨i,v,k.trans e⟩

end SU8.RAM
