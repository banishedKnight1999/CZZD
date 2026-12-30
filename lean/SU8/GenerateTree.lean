import SU8.GenerateOperations

/-! Generate a register expression uniformly at every size. The next state and the
carried values are generated once per iteration, with the whole loop counter
charged. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.Program
variable {k j : ℕ} {l t : Family s}
theorem Gen.cycling (e : Closed s) (u : Num s a) (k j : ℕ) (z : Bool)
    (p : Gen s f) (q : Gen s g) (v : Gen s h) (x : Gen s l) (y : Gen s t) :
    Gen s (fun i => Board.cycling ⟨a i,k⟩ j z (f i) (g i) (h i) (l i) (t i)) := by
  let last := fun i => k*width (a i)
  let code := fun i => Board.unroll ⟨a i,k⟩ j (f i) (g i) (h i) (l i) (t i)
  let r := Generator.repeatRule (s:=s) last code
  have c := u.bits.prefix k
  have d : Gen s (fun i => code i (last i)) := by
    apply Gen.repeatRule (u.length.prefix k) c code
    · exact Gen.start (u.base r) k j (p.base r e) (q.base r e) (v.base r e)
    intro _ ih
    exact ih.pipe (Gen.tick (u.step r) k j (x.step r e) (y.step r e) (r.index c))
  exact d.pipe (Gen.grab (u.prefix k) (Num.lit s (if z then 2 else 1)))

theorem Gen.lower (e : Closed s) (u : Num s a) (k : ℕ) {P : Type} (d : Layout P)
    (t : Program.Tree P) : Gen s (fun i => Board.lower ⟨a i,k⟩ d t) := by
  have w := u.prefix k
  induction t with
  | lit x => exact Gen.fixed w (Num.lit _ x)
  | load x => exact Gen.grab w (Num.lit _ (d.index x))
  | size => exact Gen.fixed w u
  | bin o _ _ ix iy => exact (Gen.primitive w o).call (ix d) (iy d)
  | mux _ _ _ it ix iy => exact Gen.choose w (it d) (ix d) (iy d)
  | «repeat» z _ _ _ _ _ it ix iy ic iv =>
    exact Gen.cycling e u k d.slots z (it d) (ix d) (iy d) (ic d.inside) (iv d.inside)

end SU8.Generator
