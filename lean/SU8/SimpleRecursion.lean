import SU8.GenerateRecursion

/-! Specialize the recurrence to iteration on a single counter. A closed generator
is independent of its caller's recursion history. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def repeatRule (a : Amount s) (z : s.Input → ℕ → Sheet) : Rule s :=
  ⟨a,fun i j _ => z i j,fun _ _ _ => True⟩

theorem Gen.repeatRule (u : Num s a) (v : Cheap s a) (z : s.Input → ℕ → Sheet)
    (p : let r := Generator.repeatRule a z
         Gen r.base (fun i => z i.i 0))
    (q : let r := Generator.repeatRule a z
         Gen r.step (fun i => z i.i i.j) → Gen r.step (fun i => z i.i (i.j+1))) :
    Gen s (fun i => z i (a i)) := by
  let r := Generator.repeatRule a z
  apply r.generate u v (Num.lit s 0) (fun _ => trivial) p
  apply q
  exact r.previous (Num.lit r.step 0) (fun _ => trivial)

def Closed (s : World) := ∀ i j, ¬ s.accept i j

theorem Gen.base (p : Gen s f) (r : Rule s) (e : Closed s) :
    Gen r.base (fun u => f u.i) := by
  obtain ⟨x,A,h,v⟩ := p
  refine ⟨.outer x,_,h.add (Light.lit 1),fun i u z _ => ?_⟩
  rw [Pattern.run]
  have t := v i.i u z (fun j h => False.elim (e _ j h))
  exact t.extra (by rw [add_assoc];exact le_rfl)

theorem Gen.step (p : Gen s f) (r : Rule s) (e : Closed s) :
    Gen r.step (fun u => f u.i) := by
  obtain ⟨x,A,h,v⟩ := p
  refine ⟨.outer (.outer x),_,h.add (Light.lit 2),fun i u z _ => ?_⟩
  rw [Pattern.run,Pattern.run]
  have t := v i.i u z (fun j h => False.elim (e _ j h))
  exact (t.extra (k:=1) le_rfl).extra (by rw [add_assoc,add_assoc];exact le_rfl)

theorem Num.succ (v : Num s a) : Num s (fun i => a i+1) := v.add (Num.lit s 1)

theorem Cheap.succ (v : Cheap s a) : Cheap s (fun i => a i+1) := v.add (Cheap.lit s 1)

theorem Num.double (v : Num s a) : Num s (fun i => 2*a i) := (Num.lit s 2).mul v

theorem Num.power (v : Num s a) (u : Cheap s a) : Num s (fun i => 2^a i) := v.pow u

end SU8.Generator
