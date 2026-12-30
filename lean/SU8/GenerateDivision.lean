import SU8.GenerateProduct
import SU8.GenerateScale
import SU8.DivideSheet

/-! Generate the fixed number of normalized reciprocal iterations and the final
correction. The initial power-of-two literals are included. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.correction (u : Num s w) :
    Gen s (fun i => Board.correction (w i)) := by
  have v := u.prefix 16
  have t := (Gen.product v).call (Gen.grab v (Num.lit s 1)) (Gen.grab v (Num.lit s 0))
  apply Gen.sub v _ t
  apply Gen.const v
  apply (Wide.pow (w:=fun i => 16*w i) (((u.prefix 4).bump 8).succ) (by intro i;dsimp;omega)).congr
  intro i
  rw [Division.unit,Division.precision,pow_succ,mul_comm]

theorem Gen.newInverse (u : Num s w) :
    Gen s (fun i => Board.newInverse (w i)) := by
  have v := u.prefix 16
  exact Gen.right v ((u.prefix 4).bump 8)
    ((Gen.product v).call (Gen.grab v (Num.lit s 0)) (Gen.correction u))

theorem Gen.recip (u : Num s w) (p : Num s a) (b : Cheap s a) :
    Gen s (fun i => Board.recip (w i) (a i)) := by
  let r := Generator.repeatRule (s:=s) a (fun i => Board.recip (w i))
  apply Gen.repeatRule p b (fun i => Board.recip (w i))
  · have k := u.base r
    have b := Gen.const (k.prefix 16) (Wide.pow ((k.prefix 3).bump 8) (by intro i;omega))
    exact b.pair (Gen.grab k (Num.lit _ 1))
  intro _ ih
  have v := u.step r
  exact ih.pipe ((Gen.newInverse v).pair (Gen.grab v (Num.lit _ 1)))

theorem Gen.guess (u : Num s w) : Gen s (fun i => Board.guess (w i)) := by
  have v := u.prefix 16
  have r := Gen.recip u ((u.length.bump 4).bump 2) ((u.bits.bump 4).bump 2)
  exact Gen.right v ((u.prefix 4).bump 8)
    ((Gen.product v).call (Gen.grab v (Num.lit s 0)) r)

theorem Gen.rectify (u : Num s w) : Gen s (fun i => Board.rectify (w i)) := by
  have v := u.prefix 16
  have p := Gen.guess u
  have k := Gen.add v p (Gen.fixed (Num.lit _ 1) (Num.lit _ 1))
  have t := (Gen.product v).call k (Gen.grab v (Num.lit _ 1))
  exact Gen.mux v (Gen.leq v.double t (Gen.grab v (Num.lit _ 0))) k p

theorem Gen.quotient (u : Num s w) : Gen s (fun i => Board.quotient (w i)) := by
  have t := Gen.fixed (Num.lit s 1) (Num.lit s 0)
  have e := Gen.leq u (Gen.grab u (Num.lit _ 1)) (Gen.fixed u (Num.lit _ 0))
  exact Gen.mux u e t ((Gen.normalizer u u.length u.bits).pipe (Gen.rectify u))

end SU8.Generator
