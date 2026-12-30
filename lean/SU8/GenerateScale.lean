import SU8.GenerateShort
import SU8.NormalizeSheet

/-! Normalization uses one public shift per binary digit of the operand width. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.resize (p : Num s w) (t : Num s a) (u : Num s b) :
    Gen s (fun i => Board.resize (w i) (a i) (b i)) :=
  Gen.left p.double t (Gen.grab p.double u)

theorem Gen.moving (p : Num s w) (t : Num s a) (u : Num s b) :
    Gen s (fun i => Board.moving (w i) (a i) (b i)) := by
  have v := p.prefix 4
  have k := Gen.const v (Wide.pow p (by intro i;omega))
  exact Gen.mux v (Gen.leq v k (Gen.resize p t (Num.lit s 1))) (Gen.grab v u) (Gen.resize p t u)

theorem Gen.slide (p : Num s w) (t : Num s a) (v : Cheap s a) :
    Gen s (fun i => Board.slide (w i) (a i)) := by
  have d := t.pow v
  have g := Num.lit s
  exact Gen.ite d p ((Gen.moving p d (g 0)).pair (Gen.moving p d (g 1)))
    ((Gen.grab p.double (g 0)).pair (Gen.grab p.double (g 1)))

theorem Gen.normalizer (p : Num s w) (t : Num s a) (v : Cheap s a) :
    Gen s (fun i => Board.normalizer (w i) (a i)) := by
  let r := Generator.repeatRule (s:=s) a (fun i => Board.normalizer (w i))
  apply Gen.repeatRule t v (fun i => Board.normalizer (w i))
  · have z := (p.base r).double
    exact (Gen.grab z (Num.lit _ 0)).pair (Gen.grab z (Num.lit _ 1))
  intro _ ih
  exact (Gen.slide (p.step r) (r.index v) (r.short v)).pipe ih

end SU8.Generator
