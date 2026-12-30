import SU8.GenerateDivisorLeaf
import SU8.GenerateProduct
import SU8.DivisorJoin

/-! The signed mask is charged to its full destination width. Each row action
generates both fast products. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.CommonDivisor
variable {l t : Family s}
theorem Gen.mul (p : Num s w) (u : Gen s f) (v : Gen s g) :
    Gen s (fun i => CommonDivisor.mul (w i) (f i) (g i)) := (Gen.product p).call u v

theorem Gen.dot (p : Num s w) (u : Gen s f) (v : Gen s g) (x : Gen s h) (y : Gen s l) :
    Gen s (fun i => CommonDivisor.dot (w i) (f i) (g i) (h i) (l i)) :=
  Gen.crop p (Gen.add p (Gen.mul p u x) (Gen.mul p v y))

theorem Gen.negative (p : Num s w) (u : Num s a) :
    Gen s (fun i => CommonDivisor.negative (w i) (a i)) :=
  Gen.leq p.succ (Gen.const p.succ (Wide.pow p (by intro i;omega))) (Gen.grab p.succ u)

theorem Gen.widen (p : Num s w) (q : Num s b) (u : Num s a) (e : ∀ i, w i ≤ b i+1) :
    Gen s (fun i => CommonDivisor.widen (w i) (b i) (a i)) := by
  have x := Gen.grab p.succ u
  have y := Gen.const q ((Wide.pow q (by intro i;omega)).sub
    (Wide.pow p.succ (by intro i;have := e i;omega)))
  exact Gen.mux q (Gen.negative p u) (Gen.add q x y) x

theorem Gen.absWord (p : Num s w) (u : Num s a) :
    Gen s (fun i => CommonDivisor.absWord (w i) (a i)) := by
  have x := Gen.grab p.succ u
  have k := p.bump 2
  have y := Gen.const k (Wide.pow p.succ (by intro i;omega))
  exact Gen.mux p.succ (Gen.negative p u) (Gen.sub k y x) x

theorem Gen.applyRow (p : Num s w) (u : Num s a) :
    Gen s (fun i => CommonDivisor.applyRow (w i) (a i)) := by
  have n := p.add p
  exact Gen.right p p (Gen.dot n (Gen.widen p.succ n u (by intro i;omega))
    (Gen.widen p.succ n u.succ (by intro i;omega))
    (Gen.grab n (Num.lit _ 5)) (Gen.grab n (Num.lit _ 6)))

theorem Gen.mixed (p : Num s w) (u : Num s a) (v : Num s b) :
    Gen s (fun i => CommonDivisor.mixed (w i) (a i) (b i)) := by
  have n := (p.add p).bump 2
  have k {z : Amount s} (e : Num s z) := Gen.widen p.succ n e (by intro i;omega)
  exact Gen.dot n (k u) (k u.succ) (k v) (k (v.bump 2))

end SU8.Generator
