import SU8.GenerateSpectrum
import SU8.SheetLayer

/-! At each merge the active interval lies in the original row array. Its starting
index and both child indices therefore fit in small control registers. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def gatherRule (s : World) (b w a : Amount s) : Rule s where
  count := a
  value i := Board.gather (b i) (w i)
  valid i j x := x+2^j ≤ 2^a i

theorem Gen.gather (u : Num s a) (v : Cheap s a) (q : Num s b) (p : Num s w) :
    Gen s (fun i => Board.gather (b i) (w i) (a i) 0) := by
  let r := gatherRule s b w a
  apply r.generate u v (Num.lit s 0) (fun i => (zero_add _).le)
  · have h : Num r.base (fun t => t.x) := by
      apply r.start
      apply ((u.pow v).bits.base r).weaken
      intro t
      have e : t.x+2^0 ≤ 2^a t.i := t.ok
      exact width_mono ((Nat.le_add_right _ _).trans e)
    exact Gen.grab (p.base r) h
  have h : Num r.step (fun t => t.x) := by
    apply r.arg
    apply ((u.pow v).bits.step r).weaken
    intro t
    have e : t.x+2^(t.j+1) ≤ 2^a t.i := t.ok
    exact width_mono ((Nat.le_add_right _ _).trans e)
  have d := (r.index v).pow (r.short v)
  have l := d.mul (((p.step r).add (q.step r)).succ)
  have a₀ := r.previous h (by
    intro t
    have e : t.x+2^(t.j+1) ≤ 2^a t.i := t.ok
    rw [pow_succ] at e
    change t.x+2^t.j ≤ 2^a t.i
    omega)
  have a₁ := r.previous (h.add d) (by
    intro t
    have e : t.x+2^(t.j+1) ≤ 2^a t.i := t.ok
    rw [pow_succ] at e
    change t.x+2^t.j+2^t.j ≤ 2^a t.i
    omega)
  have k := (q.step r).mul d
  exact Gen.add (l.add k) a₀ (Gen.left l k a₁)

theorem Gen.level (u : Num s a) (v : Cheap s a) (z : Gen s f) :
    Gen s (fun i => Board.level (a i) (f i)) :=
  (Gen.convolution u v z).pipe (Gen.gather u.succ v.succ (u.pow v) ((u.pow v).prefix 4).succ)

end SU8.Generator
