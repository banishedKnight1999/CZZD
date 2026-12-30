import SU8.GenerateRadix
import SU8.SheetConvolution

/-! The frequency index selects the exact bit offset and the matching product. No
transform coefficients are supplied to the generator. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.padBox (u : Num s a) (v : Cheap s a) (q : Num s b) :
    Gen s (fun i => Board.padBox (a i) (b i)) := by
  have d := u.succ.pow v.succ
  have e := (u.pow v).each (fun i => 2^(a i+1))
  have j := d.idx
  apply Gen.many (z:=fun i j => if j < 2^a i then extract (2^a i) (b i) (2^a i*j)
    else Board.const 1 0) d
  exact Gen.ite j e (Gen.copy e (q.each _) (e.mul j)) (Gen.fixed (Num.lit _ 1) (Num.lit _ 0))

theorem Gen.spectrum (u : Num s a) (v : Cheap s a) (q : Num s b) :
    Gen s (fun i => Board.spectrum (a i) (b i)) :=
  (Gen.padBox u v q).pipe (Gen.radix ((u.pow v).prefix 4) u.succ v.succ)

theorem Gen.cross (p : Num s w) (u : Num s a) (z : Gen s f) (q : Num s b) :
    Gen s (fun i => Board.cross (w i) (a i) (f i) (b i)) :=
  (z.call (Gen.grab p.succ q) (Gen.grab p.succ (u.add q))).pipe (Gen.foldBox p)

theorem Gen.pointwise (u : Num s a) (v : Cheap s a) (z : Gen s f) :
    Gen s (fun i => Board.pointwise (a i) (f i)) := by
  have d := u.succ.pow v.succ
  have k := (u.pow v).prefix 4
  have m := Gen.cat d (Gen.spectrum u v (Num.lit _ 0)) (Gen.spectrum u v (Num.lit _ 1))
  exact m.pipe (Gen.many (z:=fun i => Board.cross (BinaryTransform.width (a i))
    (2^(a i+1)) (f i)) d (Gen.cross (k.each _) (d.each _) (z.each _) d.idx))

theorem Gen.backward (u : Num s a) (v : Cheap s a) (q : Num s b) :
    Gen s (fun i => Board.lane (BinaryTransform.width (a i)) (BinaryTransform.adjust (a i))
      (BinaryTransform.reverse (2^(a i+1)) (b i))) := by
  have n := (u.pow v).prefix 4
  have k := n.double.sub u.succ
  have d := u.succ.pow v.succ
  apply (Gen.ite q (Num.lit s 1) (Gen.lane n k (Num.lit s 0)) (Gen.lane n k (d.sub q))).congr
  intro i
  by_cases h : b i = 0
  · simp [BinaryTransform.reverse,h,BinaryTransform.width,BinaryTransform.adjust]
  have l : ¬b i < 1 := by omega
  simp [BinaryTransform.reverse,h,l,BinaryTransform.width,BinaryTransform.adjust]

theorem Gen.unscale (u : Num s a) (v : Cheap s a) :
    Gen s (fun i => Board.unscale (a i)) := by
  have d := u.succ.pow v.succ
  apply (Gen.radix ((u.pow v).prefix 4) u.succ v.succ).pipe
  exact Gen.many (z:=fun i j => Board.lane (BinaryTransform.width (a i))
    (BinaryTransform.adjust (a i)) (BinaryTransform.reverse (2^(a i+1)) j)) d
    (Gen.backward (u.each _) (v.each _) d.idx)

theorem Gen.convolution (u : Num s a) (v : Cheap s a) (z : Gen s f) :
    Gen s (fun i => Board.convolution (a i) (f i)) :=
  (Gen.pointwise u v z).pipe (Gen.unscale u v)

end SU8.Generator
