import SU8.WordSheet

/-! Append-only bit code. A stored clock gives the next address without a scan of
the previous instructions. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
structure Buffer (P : Type) where
  cells : Tape P
  len : ℕ
  size : cells.length = len

def start (P : Type) : Buffer P := ⟨[],0,rfl⟩

def At (u : P → Bool) (t : Buffer P) (p : Pin P) (v : Bool) : Prop :=
  p.ok t.len ∧ p.read u (Net.eval u t.cells) = v

structure Goes (u : P → Bool) (t b : Buffer P) (budget : ℕ) : Prop where
  fits : b.len ≤ t.len + budget
  safe : Net.safe t.cells → Net.safe b.cells
  stable : ∀ {p v}, At u t p v → At u b p v

variable {t b d : Buffer P} {p q r : Pin P} {x y z : Bool}

theorem Goes.skip (t : Buffer P) : Goes u t t 0 := ⟨le_rfl,id,id⟩

theorem Goes.seq (e : Goes u t b k) (f : Goes u b d n) : Goes u t d (k+n) := by
  have := e.fits
  have := f.fits
  exact ⟨by omega,fun h => f.safe (e.safe h),fun h => f.stable (e.stable h)⟩

theorem Goes.pad (e : Goes u t b k) (h : k ≤ m) : Goes u t b m :=
  ⟨e.fits.trans (Nat.add_le_add_left h _),e.safe,e.stable⟩

theorem At.mono (h : At u t p x) (e : Goes u t b k) : At u b p x := e.stable h

theorem literal (t : Buffer P) (x : Bool) : At u t (.lit x) x := ⟨trivial,rfl⟩
theorem port (t : Buffer P) (a : P) : At u t (.port a) (u a) := ⟨trivial,rfl⟩

def gate (t : Buffer P) (p q : Pin P) (f : Bool → Bool → Bool) : Buffer P × Pin P :=
  (⟨⟨p,q,truth f⟩::t.cells,t.len+1,by simp [t.size]⟩,.loc t.len)

theorem gate_eval (a : At u t p x) (b : At u t q y) (f : Bool → Bool → Bool) :
    Goes u t (gate t p q f).1 1 ∧ At u (gate t p q f).1 (gate t p q f).2 (f x y) := by
  have c : (Net.eval u t.cells).size = t.len := (clock u _).trans t.size
  refine ⟨⟨le_rfl,?_,?_⟩,Nat.lt_succ_self _,?_⟩
  · intro h
    simp only [gate,safe,t.size]
    exact ⟨a.1,b.1,h⟩
  · intro s v h
    refine ⟨?_,?_⟩
    · cases s with
      | lit | port => trivial
      | loc i => exact Nat.lt_succ_of_lt h.1
    · simp only [gate,eval_cons,Cell.step]
      exact (Pin.stable h.1 u _ c _).trans h.2
  · simp only [gate,eval_cons,Cell.step,a.2,b.2,truth_eval]
    rw [Pin.read,Array.getElem?_push,if_pos c.symm]
    rfl

variable {t : Buffer P} {p q r : Pin P} {x y z : Bool}

def switch (t : Buffer P) (p q r : Pin P) : Buffer P × Pin P :=
  let a := gate t p q (· && ·)
  let b := gate a.1 p r (fun x y => !x && y)
  gate b.1 a.2 b.2 (· || ·)

theorem switch_eval (a : At u t p x) (b : At u t q y) (c : At u t r z) :
    Goes u t (switch t p q r).1 3 ∧ At u (switch t p q r).1 (switch t p q r).2
      (if x then y else z) := by
  obtain ⟨e,h⟩ := gate_eval a b (· && ·)
  obtain ⟨f,i⟩ := gate_eval (a.mono e) (c.mono e) (fun v w => !v && w)
  obtain ⟨g,j⟩ := gate_eval (h.mono f) i (· || ·)
  refine ⟨(e.seq f).seq g,?_⟩
  rw [show (if x then y else z) = ((x && y) || (!x && z)) by cases x <;> simp]
  exact j

def triple (t : Buffer P) (p q r : Pin P) (f : Bool → Bool → Bool → Bool) :
    Buffer P × Pin P :=
  let a := gate t q r (f true)
  let b := gate a.1 q r (f false)
  switch b.1 p a.2 b.2

theorem triple_eval (a : At u t p x) (b : At u t q y) (c : At u t r z)
    (f : Bool → Bool → Bool → Bool) :
    Goes u t (triple t p q r f).1 5 ∧
    At u (triple t p q r f).1 (triple t p q r f).2 (f x y z) := by
  obtain ⟨e,h⟩ := gate_eval b c (f true)
  obtain ⟨d,i⟩ := gate_eval (b.mono e) (c.mono e) (f false)
  obtain ⟨g,j⟩ := switch_eval (a.mono (e.seq d)) (h.mono d) i
  refine ⟨(e.seq d).seq g,?_⟩
  rw [show f x y z = (if x then f true y z else f false y z) by cases x <;> rfl]
  exact j

end SU8.Wiring
