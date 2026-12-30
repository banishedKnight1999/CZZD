import SU8.BitStep
import SU8.BitPipeline

/-! A finite run reaches an empty control stack with the exact accumulated price.
After halting, a larger simulation budget leaves the output and price unchanged. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

theorem Run.dispatches (h : Run Γ p a b n) (π : Stack) (k : ℕ) :
    Visits ⟨a,(Γ,p)::π,k⟩ ⟨b,π,k+n⟩ n := by
  induction h generalizing π k with
  | op o => exact (Visits.next _).pad (op_pos _ _)
  | @seq G p a b m q c n _ _ l r =>
    have e := (l ((G,q)::π) (k+1)).join (r π (k+1+m))
    rw [show k+(m+n+1) = k+1+m+n by omega]
    exact Visits.first e
  | @yes a G p b m q t h _ ih =>
    have e := (ih π (k+t.fee a))
    refine Visits.pad (m:=m+1) (Visits.first ?_) (by have := test_pos t a;omega)
    simp only [step,dispatch,h,if_true,← add_assoc]
    exact e
  | @no a G q b m p t h _ ih =>
    have e := ih π (k+t.fee a)
    refine Visits.pad (m:=m+1) (Visits.first ?_) (by have := test_pos t a;omega)
    simp only [step,dispatch,h,Bool.false_eq_true,if_false,← add_assoc]
    exact e
  | recur _ ih | call _ ih | up _ ih =>
    apply Visits.first
    rw [Nat.add_comm _ 1,← Nat.add_assoc]
    exact ih π (k+1)

def beginRun (p : Code) (w : Word) : Machine := ⟨start w,[([],p)],0⟩

def result (z : Machine) : Option (Word × Word) :=
  if z.stack.isEmpty then some (z.data.ports.first,z.data.ports.second) else none

def execution (p : Code) (w : Word) (n : ℕ) := simulateFor n (beginRun p w)

def Halts (p : Code) (w : Word) (pair : Word × Word) (cost : ℕ) :=
  ∃ k ≤ cost, ∃ a, execution p w k = ⟨a,[],cost⟩ ∧ a.ports = answer pair.1 pair.2

variable {pair pair' : Word × Word}

theorem Returns.halts (h : Returns p w pair m) : ∃ n ≤ m, Halts p w pair n := by
  obtain ⟨a,⟨n,d,e⟩,u⟩ := h
  obtain ⟨k,g,j⟩ := d.dispatches [] 0
  rw [zero_add] at g
  exact ⟨_,e,k,j,a,g,u⟩

theorem Halts.stable (h : Halts p w pair m) (e : m ≤ n) :
    result (execution p w n) = some pair ∧ (execution p w n).spent = m := by
  obtain ⟨i,d,a,t,r⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (d.trans e)
  rw [execution,advance_add,← execution,t,done]
  simp [result,r,answer]

theorem Halts.unique (h : Halts p w pair m) (v : Halts p w pair' n) :
    pair = pair' ∧ m = n := by
  obtain ⟨a,b⟩ := h.stable (le_max_left m n)
  obtain ⟨c,d⟩ := v.stable (le_max_right m n)
  exact ⟨Option.some.inj (a.symm.trans c),b.symm.trans d⟩

end SU8.BitRAM
