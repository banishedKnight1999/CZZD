import SU8.GenerateBinary
import SU8.DivisorLeaf

/-! Emit the finite sign and counter logic at a leaf of the gcd recursion. Register
shifts and constants are computed from the counter width. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.CommonDivisor
variable {l t : Family s}
theorem Gen.fixedUnit (s : World) (o : UnitOp) : Gen s (fun _ => .unit o) := by
  have k := Num.lit s
  cases o with
  | copy i j n => exact Gen.copy (k n) (k i) (k j)
  | lit n x => exact Gen.fixed (k n) (k x)
  | up n i => exact Gen.unit .up (k n) (k i) (k 0)
  | plus n => exact Gen.unit .plus (k n) (k 0) (k 0)
  | minus n => exact Gen.unit .minus (k n) (k 0) (k 0)
  | cmp n => exact Gen.unit .cmp (k n) (k 0) (k 0)
  | choose n => exact Gen.unit .choose (k n) (k 0) (k 0)
  | lut t => exact Gen.table s t

theorem Gen.node (s : World) (z : Sheet) : Gen s (fun _ => z) := by
  induction z with
  | empty => exact Gen.empty _
  | unit o => exact Gen.fixedUnit s o
  | cat n _ _ p q => exact Gen.cat (Num.lit s n) p q
  | pipe _ _ p q => exact p.pipe q

theorem Gen.triple (p : Gen s f) (q : Gen s g) (r : Gen s h) :
    Gen s (fun i => CommonDivisor.triple (f i) (g i) (h i)) := p.pair (q.pair r)

theorem Gen.five (p : Gen s f) (q : Gen s g) (r : Gen s h) (u : Gen s l) (v : Gen s t) :
    Gen s (fun i => CommonDivisor.five (f i) (g i) (h i) (l i) (t i)) :=
  p.pair (q.pair (r.triple u v))

theorem Gen.switchRows (u : Num s a) (v : Cheap s a) :
    Gen s (fun i => CommonDivisor.switchRows (a i)) :=
  Gen.leq (u.bump 3) (Gen.fixed (u.bump 3) (u.pow v).succ) (Gen.grab (u.bump 3) (Num.lit _ 0))

theorem Gen.countNext (u : Num s a) (v : Cheap s a) :
    Gen s (fun i => CommonDivisor.countNext (a i)) := by
  have w := u.bump 3
  have k := Num.lit s
  have x := Gen.grab w (k 0)
  have p := Gen.fixed w ((u.pow v).double.bump 2)
  exact Gen.mux w (Gen.node s testEven) (Gen.add w x (Gen.fixed w (k 1)))
    (Gen.mux w (Gen.switchRows u v) (Gen.sub w p x) (Gen.add w x (Gen.fixed w (k 2))))

theorem Gen.leaf (u : Num s a) (v : Cheap s a) :
    Gen s (fun i => CommonDivisor.leaf (a i)) := by
  have k := Num.lit s
  have d := Gen.mux (k 1) (Gen.node s testEven) (Gen.node s (Board.const 1 0)) (Gen.switchRows u v)
  have z := Gen.node s (Board.const 4 0)
  have t := Gen.node s (Board.const 4 4)
  exact Gen.five (Gen.countNext u v) (Gen.mux (k 4) d z t) (Gen.mux (k 4) d t z)
    (Gen.node s (Board.mux 4 testEven (Board.const 4 0) signPin))
    (Gen.node s (Board.mux 4 testEven (Board.const 4 2) (Board.const 4 1)))

end SU8.Generator
