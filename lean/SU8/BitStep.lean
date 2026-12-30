import SU8.BitMeter

/-! One deterministic dispatch. All branches inspect one bit or a blank marker. The
cost accumulator is an observation of the run and cannot be read by the program. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

abbrev Frame := List Code × Code
abbrev Stack := List Frame

structure Machine where
  data : State
  stack : Stack
  spent : ℕ

variable {π τ : Stack} {z z' z'' : Machine}

def dispatch (a : State) (π : Stack) (n : ℕ) (Γ : List Code) : Code → Machine
  | .op o => ⟨o.act a,π,n+o.fee a⟩
  | .seq p q => ⟨a,(Γ,p)::(Γ,q)::π,n+1⟩
  | .test t p q => ⟨a,(Γ,if t.read a then p else q)::π,n+t.fee a⟩
  | .recur p => ⟨a,(p::Γ,p)::π,n+1⟩
  | .call =>
    match Γ with
    | [] => ⟨a,π,n+1⟩
    | p::G => ⟨a,(p::G,p)::π,n+1⟩
  | .up p => ⟨a,(Γ.tail,p)::π,n+1⟩

def step (z : Machine) : Machine :=
  match z.stack with
  | [] => z
  | (Γ,p)::s => dispatch z.data s z.spent Γ p

def simulateFor : ℕ → Machine → Machine
  | 0,z => z
  | k+1,z => if z.stack.isEmpty then z else simulateFor k (step z)

theorem done (n m : ℕ) (a : State) :
    simulateFor n ⟨a,[],m⟩ = ⟨a,[],m⟩ := by
  cases n <;> rfl

theorem advance (n : ℕ) (z : Machine) :
    simulateFor (n+1) z = simulateFor n (step z) := by
  obtain ⟨a,_|⟨G,p⟩,m⟩ := z
  · exact (done _ _ _).symm
  rfl

theorem advance_add (m n : ℕ) (z : Machine) :
    simulateFor (m+n) z = simulateFor n (simulateFor m z) := by
  induction m generalizing z with
  | zero => rw [zero_add];rfl
  | succ m ih => rw [Nat.succ_add,advance,advance,ih]

def Visits (z z' : Machine) (m : ℕ) := ∃ k, simulateFor k z = z' ∧ k ≤ m

theorem Visits.next (z : Machine) : Visits z (step z) 1 := ⟨1,advance 0 z,le_rfl⟩

theorem Visits.pad (h : Visits z z' m) (e : m ≤ n) : Visits z z' n := by
  obtain ⟨k,t,u⟩ := h
  exact ⟨k,t,u.trans e⟩

theorem Visits.join (l : Visits z z' m) (r : Visits z' z'' n) :
    Visits z z'' (m+n) := by
  obtain ⟨i,g,u⟩ := l
  obtain ⟨j,t,v⟩ := r
  exact ⟨i+j,by rw [advance_add,g,t],Nat.add_le_add u v⟩

theorem Visits.first (h : Visits (step z) z' n) : Visits z z' (n+1) :=
  ((Visits.next _).join h).pad (by omega)

theorem op_pos (o : Op) (a : State) : 1 ≤ o.fee a := by
  cases o <;> simp only [Op.fee] <;> omega

theorem test_pos (t : Test) (a : State) : 1 ≤ t.fee a := by
  cases t <;> simp only [Test.fee] <;> omega

end SU8.BitRAM
