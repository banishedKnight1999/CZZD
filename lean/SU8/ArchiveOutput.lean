import SU8.SheetWires
import SU8.WireFormat

/-! Pin lists follow the serialization convention. Each output bit has a valid
address and the declared value. -/
open SU8.Net SU8.Board SU8.Wiring SU8.Encoding SU8.WireFormat
namespace SU8.UniformCompiler
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {L p k n : ℕ} {P : Type} {u : P → Bool} {t : Buffer P}
def Shows (u : P → Bool) (t : Buffer P) (s : List (Pin P)) (v : List Bool) :=
  (∀ a ∈ s, a.ok t.len) ∧ s.map (Pin.read u (Net.eval u t.cells)) = v

variable {a b : List (Pin P)} {x y : List Bool}

theorem Shows.append (h : Shows u t a x) (g : Shows u t b y) : Shows u t (a++b) (x++y) :=
  ⟨fun p e => (List.mem_append.mp e).elim (h.1 p) (g.1 p),by rw [List.map_append,h.2,g.2]⟩

theorem Shows.cons {q : Pin P} {v : Bool} (h : At u t q v) (g : Shows u t b y) :
    Shows u t (q::b) (v::y) := by
  refine ⟨?_,by rw [List.map_cons,h.2,g.2]⟩
  intro a e
  rcases List.mem_cons.mp e with rfl|d
  · exact h.1
  · exact g.1 a d

theorem shows_lits (t : Buffer P) (l : List Bool) : Shows u t (l.map Pin.lit) l := by
  induction l with
  | nil => exact ⟨by simp,rfl⟩
  | cons b l ih => exact Shows.cons (literal t b) ih

def codePins (n : ℕ) (a : Line P) :=
  (List.ofFn (fun i : Fin n => a i.val)).reverse

theorem shows_binary {a : Line P} {v : ℕ} (h : Bits u t a v) (n : ℕ) :
    Shows u t (codePins n a) (binary n v) := by
  constructor
  · intro q e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp e)
    exact (h i).1
  rw [codePins,List.map_reverse,List.map_ofFn,binary]
  exact congrArg List.reverse (congrArg List.ofFn (funext fun i => (h i).2))

def fieldPins (p : ℕ) : {n : ℕ} → (Fin n → Line P) → List (Pin P)
  | 0, _ => []
  | _+1, f => codePins (p+9) (f 0) ++ fieldPins p (fun j => f j.succ)

theorem shows_fields {a : Fin n → Line P} {v : Fin n → Digit p}
    (h : ∀ i, Bits u t (a i) (twos (v i))) :
    Shows u t (fieldPins p a) (WireFormat.sequence v) := by
  induction n with
  | zero => exact ⟨by simp [fieldPins],rfl⟩
  | succ n ih =>
    rw [fieldPins,WireFormat.sequence,fieldBits]
    exact (shows_binary (h 0) _).append (ih (a:=fun i => a i.succ)
      (v:=fun i => v i.succ) (fun i => h i.succ))

def message (p : ℕ) (a : Archive P) : List (Pin P) :=
  (leader p).map Pin.lit ++ peek a 0 0 :: fieldPins p (fun i : Fin 63 => peek a (i.val+2))

def proofBits (a : Archive P) := codePins 44 (peek a 1)

theorem shows_message {a : Archive P} {w : Code p}
    (h : Bits u t (peek a 0) w.1.toNat)
    (g : ∀ i : Fin 63, Bits u t (peek a (i.val+2)) (twos (fields w.2 i))) :
    Shows u t (message p a) (WireFormat.write w) := by
  have e := h 0
  rw [show w.1.toNat.testBit 0 = w.1 by cases w.1 <;> rfl] at e
  exact (shows_lits _ _).append (Shows.cons e (shows_fields
    (a:=fun i : Fin 63 => peek a (i.val+2)) (v:=fields w.2) g))

end SU8.UniformCompiler
