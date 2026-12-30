import SU8.GenerateResidues
import SU8.SheetTransform

/-! Compute the source row, stride, shift and sign of each butterfly from its index and level. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.combine (v : Num s w) (p : Num s a) (e : Cheap s a) (q : Num s b)
    (j : Num s c) :
    Gen s (fun i => Board.combine (w i) (a i) (b i) (c i)) := by
  have u := p.pow e
  have d := j.sub u
  have l := (Gen.plusBox v).call (Gen.grab v.succ j) (Gen.lane v (q.mul j) (u.add j))
  have r := (Gen.minusBox v).call (Gen.grab v.succ d) (Gen.lane v (q.mul d) (u.add d))
  apply (Gen.ite j u l r).congr
  intro i
  by_cases hj : c i < 2^a i <;> simp [Board.combine,hj]

theorem Gen.stride (v : Num s w) (p : Num s a) (e : Cheap s a) (q : Num s b) :
    Gen s (fun i => Board.stride (w i) (a i) (b i)) := by
  have t := p.pow e
  exact Gen.many (z:=fun i j => Board.grab (w i+1) (2*j+b i)) t
    (Gen.grab (v.succ.each _) (t.idx.double.add (q.each _)))

theorem Gen.rows (v : Num s w) (p : Num s a) (e : Cheap s a) (q : Num s b) :
    Gen s (fun i => Board.many (2^(a i+1)) (Board.combine (w i) (a i) (b i))) := by
  have t := p.succ.pow e.succ
  exact Gen.many (z:=fun i => Board.combine (w i) (a i) (b i)) t
    (Gen.combine (v.each _) (p.each _) (e.each _) (q.each _) t.idx)

end SU8.Generator
