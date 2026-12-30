import SU8.IndexExpressions
import SU8.SheetGrammar

/-! The control interpreter dispatches instructions from bit strings. Branches
inspect the final borrow. Loops receive their actual binary counters. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
open SU8.Board

variable {K : Type}

def operand (r : K → Digits) (i : Ix K) := run r (translate i)
def number (r : K → Digits) (i : Ix K) := read (operand r i).value
def price (r : K → Digits) (i : Ix K) := (operand r i).steps

def bind (r : K → Digits) (n : ℕ) : Option K → Digits
  | none => code n
  | some j => r j

def render {K : Type} (r : K → Digits) (prev : ℕ → Built) : Pattern K → Built
  | .empty => ⟨.empty,1⟩
  | .atom o n i j =>
    ⟨.unit (o.op (number r n) (number r i) (number r j)),price r n+price r i+price r j+1⟩
  | .cat n a b => Built.cat (number r n) (render r prev a) (render r prev b) (price r n+1)
  | .pipe a b => Built.pipe (render r prev a) (render r prev b)
  | .branch x y a b =>
    let u := operand r x
    let v := operand r y
    (if (subtract u.value v.value).2 then render r prev a else render r prev b).extra
      (u.steps+v.steps+columns u.value v.value+1)
  | .many n a =>
    (batch (fun j => render (bind r j) prev a) (number r n) 0).extra (price r n+1)
  | .again x => (prev (number r x)).extra (price r x+1)
  | .outer a => (render (fun j => r (some j)) prev a).extra 1
  | .loop n x a b =>
    (descend (fun k => render (bind r k) vacant a)
      (fun j k q => render (bind (bind r k) j) q b) (number r n) (number r x)).extra
       (price r n+price r x+1)

def Refines (x y : Built) := x.output = y.output ∧ x.time ≤ 32*y.time

variable {q q' z z' : Built}

theorem Refines.refl (q : Built) : Refines q q := ⟨rfl,by omega⟩

theorem Refines.extra (h : Refines q q') (e : n ≤ 32*k) :
    Refines (q.extra n) (q'.extra k) := by
  refine ⟨h.1,?_⟩
  simp only [Built.extra];have := h.2;omega

theorem Refines.cat (h : Refines q q') (d : Refines z z') (m : ℕ) (e : n ≤ 32*k) :
    Refines (Built.cat m q z n) (Built.cat m q' z' k) := by
  simp only [Refines,Built.cat,h.1,d.1,true_and]
  have := h.2
  have := d.2
  omega

theorem Refines.pipe (h : Refines q q') (d : Refines z z') :
    Refines (q.pipe z) (q'.pipe z') := by
  simp only [Refines,Built.pipe,h.1,d.1,true_and]
  have := h.2
  have := d.2
  omega

end SU8.IndexBits
