import SU8.BitHalting

/-! Every stack frame belongs to a finite list obtained from the source syntax.
Calling a recursive body reuses its lexical environment and cannot create new
control symbols. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

variable {D π : Stack} {t : Test}

def book (Γ : List Code) : Code → Stack
  | .seq p q => (Γ,.seq p q)::(book Γ p ++ book Γ q)
  | .test t p q => (Γ,.test t p q)::(book Γ p ++ book Γ q)
  | .recur p => (Γ,.recur p)::book (p::Γ) p
  | .up p => (Γ,.up p)::book Γ.tail p
  | .op o => [(Γ,.op o)]
  | .call => [(Γ,.call)]

def Binders (D : Stack) : List Code → Prop
  | [] => True
  | p::Γ => book (p::Γ) p ⊆ D ∧ Binders D Γ

def Allowed (D : Stack) (i : Frame) := book i.1 i.2 ⊆ D ∧ Binders D i.1

def Covered (D π : Stack) := ∀ i ∈ π, Allowed D i

theorem Allowed.mem {i : Frame} (h : Allowed D i) : i ∈ D := by
  apply h.1
  rcases i with ⟨G,p⟩
  cases p <;> simp [book]

theorem Covered.cons {i : Frame} (h : Covered D π) (e : Allowed D i) :
    Covered D (i::π) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact e
  exact h j u

theorem Binders.tail (h : Binders D Γ) : Binders D Γ.tail := by
  cases Γ
  · trivial
  exact h.2

theorem dispatch_covered (a : State) (n : ℕ) (f : Allowed D (Γ,p)) (h : Covered D π) :
    Covered D (dispatch a π n Γ p).stack := by
  rcases f with ⟨e,v⟩
  change book Γ p ⊆ D at e
  change Binders D Γ at v
  cases p with
  | op => exact h
  | seq p q =>
    rw [book] at e
    exact (h.cons (i:=(Γ,q)) ⟨fun _ r => e (List.mem_cons_of_mem _
      (List.mem_append_right _ r)),v⟩).cons (i:=(Γ,p))
      ⟨fun _ r => e (List.mem_cons_of_mem _ (List.mem_append_left _ r)),v⟩
  | test t p q =>
    rw [book] at e
    simp only [dispatch]
    split
    · exact h.cons ⟨fun _ r => e (List.mem_cons_of_mem _ (List.mem_append_left _ r)),v⟩
    exact h.cons ⟨fun _ r => e (List.mem_cons_of_mem _ (List.mem_append_right _ r)),v⟩
  | recur p =>
    rw [book] at e
    have t : book (p::Γ) p ⊆ D := fun _ r => e (List.mem_cons_of_mem _ r)
    exact h.cons (i:=(p::Γ,p)) ⟨t,t,v⟩
  | up p =>
    rw [book] at e
    exact h.cons (i:=(Γ.tail,p)) ⟨fun _ r => e (List.mem_cons_of_mem _ r),v.tail⟩
  | call =>
    cases Γ with
    | nil => exact h
    | cons p G => exact h.cons (i:=(p::G,p)) ⟨v.1,v⟩

theorem Covered.step {z : Machine} (h : Covered D z.stack) : Covered D (BitRAM.step z).stack := by
  rcases z with ⟨a,_|⟨⟨G,p⟩,rest⟩,n⟩
  · exact h
  exact dispatch_covered a n (Γ:=G) (p:=p) (h _ List.mem_cons_self)
    (fun i r => h i (List.mem_cons_of_mem _ r))

theorem Covered.all {z : Machine} (h : Covered D z.stack) (n : ℕ) :
    Covered D (simulateFor n z).stack := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih => rw [advance];exact ih h.step

theorem finite_control (p : Code) (w : Word) (n : ℕ) :
    (execution p w n).stack ⊆ book [] p := by
  have a : Covered (book [] p) [] := by intro i h;cases h
  have e : Covered (book [] p) (beginRun p w).stack :=
    a.cons (i:=([],p)) ⟨fun _ t => t,trivial⟩
  exact fun _ r => (e.all n _ r).mem

end SU8.BitRAM
