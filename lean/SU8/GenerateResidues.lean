import SU8.GenerateShort
import SU8.WordButterfly

/-! Generate the modular sums, differences and power-of-two multipliers, including
their literal masks. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.modulus (v : Num s w) :
    Gen s (fun i => Board.const (w i+4) (BinaryTransform.modulus (w i))) :=
  Gen.const (v.bump 4) ((Wide.pow v (by intro i;omega)).add ((Num.lit s 1).wide _))

theorem Gen.plusBox (v : Num s w) : Gen s (fun i => Board.plusBox (w i)) := by
  have k := v.bump 4
  have p := Gen.add k (Gen.grab k (Num.lit s 0)) (Gen.grab k (Num.lit s 1))
  have t := Gen.modulus v
  exact Gen.mux k (Gen.leq k t p) (Gen.sub k p t) p

theorem Gen.minusBox (v : Num s w) : Gen s (fun i => Board.minusBox (w i)) := by
  have k := v.bump 4
  have p := Gen.grab k (Num.lit s 0)
  have q := Gen.grab k (Num.lit s 1)
  exact Gen.mux k (Gen.leq k q p) (Gen.sub k p q) (Gen.sub k (Gen.add k p (Gen.modulus v)) q)

theorem Gen.foldBox (v : Num s w) : Gen s (fun i => Board.foldBox (w i)) :=
  (Gen.minusBox v).call (Gen.grab v (Num.lit s 0)) (Gen.copy v.succ (Num.lit s 0) v)

theorem Gen.smallTurn (v : Num s w) (p : Num s a) :
    Gen s (fun i => Board.smallTurn (w i) (a i)) :=
  (Gen.left v.succ p (Gen.grab v.succ (Num.lit s 0))).pipe (Gen.foldBox v)

theorem Gen.turnBox (v : Num s w) (p : Num s a) :
    Gen s (fun i => Board.turnBox (w i) (a i)) := by
  have t := p.mod v.double
  exact Gen.ite t v (Gen.smallTurn v t)
    ((Gen.minusBox v).call (Gen.fixed (Num.lit s 1) (Num.lit s 0)) (Gen.smallTurn v (t.sub v)))

theorem Gen.lane (v : Num s w) (p : Num s a) (q : Num s b) :
    Gen s (fun i => Board.lane (w i) (a i) (b i)) :=
  (Gen.grab v.succ q).pipe (Gen.turnBox v p)

end SU8.Generator
