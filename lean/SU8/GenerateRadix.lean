import SU8.GenerateButterfly

/-! Recursively generate the two half-size transforms. The shift times the remaining
transform length is invariant, bounding every control operand. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def radixRule (s : World) (w a : Amount s) : Rule s where
  count := a
  value i := Board.radix (w i)
  valid i j x := x*2^j = 4*2^a i

theorem radix_arg (u : Num s a) (v : Cheap s a) (w : Amount s) :
    let r := radixRule s w a
    Num r.step (fun t => t.x) := by
  let r := radixRule s w a
  apply r.arg
  apply ((((u.pow v).prefix 4).bits).step r).weaken
  intro t
  apply width_mono
  have e : t.x*2^(t.j+1) = 4*2^a t.i := t.ok
  exact (Nat.le_mul_of_pos_right t.x (by positivity : 0 < (2:ℕ)^(t.j+1))).trans_eq e

theorem Gen.radix (p : Num s w) (u : Num s a) (v : Cheap s a) :
    Gen s (fun i => Board.radix (w i) (a i) 4) := by
  let r := radixRule s w a
  apply r.generate u v (Num.lit s 4) (fun _ => rfl)
  · exact Gen.grab (p.base r).succ (Num.lit r.base 0)
  have c : Num r.step (fun t => t.x) := radix_arg u v w
  have d := r.index v
  have b := r.short v
  have g := p.step r
  have l := Num.lit r.step
  have f := r.previous (c.mul (l 2)) (by
    intro t
    have e : t.x*2^(t.j+1) = 4*2^a t.i := t.ok
    change t.x*2*2^t.j = _
    rw [pow_succ] at e
    exact (by rw [mul_assoc,mul_comm 2];exact e))
  have s₀ := (Gen.stride g d b (l 0)).pipe f
  have s₁ := (Gen.stride g d b (l 1)).pipe f
  exact (Gen.cat (d.pow b) s₀ s₁).pipe (Gen.rows g d b c)

end SU8.Generator
