import SU8.GenerateDivisorRows
import SU8.OddDivisor

/-! Emit the two children of every gcd block and combine their signed actions. The
initial counter and the two public widths have explicit programs. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.CommonDivisor
variable {l t : Family s}
theorem Gen.savePair (p : Num s w) (u : Gen s f) :
    Gen s (fun i => CommonDivisor.savePair (w i) (f i)) :=
  Gen.cat (Num.lit s 5) u ((Gen.grab p (Num.lit s 1)).pair (Gen.grab p (Num.lit s 2)))

theorem Gen.keepBlock (p : Num s w) (u : Gen s f) :
    Gen s (fun i => CommonDivisor.keepBlock (w i) (f i)) :=
  Gen.cat (Num.lit s 5) u (Gen.many (z:=fun i j => Board.grab (w i+2) (j+1)) (Num.lit s 4)
    (Gen.grab ((p.bump 2).each _) (Num.lit s 4).idx.succ))

theorem Gen.advance (u : Num s a) (p : Num s w) :
    Gen s (fun i => CommonDivisor.advance (a i) (w i)) :=
  Gen.triple (Gen.grab u.succ (Num.lit s 0)) (Gen.applyRow p (Num.lit s 1))
    (Gen.applyRow p (Num.lit s 3))

theorem Gen.fuse (u : Num s a) (p : Num s w) :
    Gen s (fun i => CommonDivisor.fuse (a i) (w i)) := by
  have k := Num.lit s
  exact Gen.five (Gen.grab u.succ (k 0)) (Gen.mixed p (k 1) (k 5)) (Gen.mixed p (k 1) (k 6))
    (Gen.mixed p (k 3) (k 5)) (Gen.mixed p (k 3) (k 6))

theorem Gen.combineBlocks (u : Num s a) (p : Num s w) (v : Gen s f) :
    Gen s (fun i => CommonDivisor.combineBlocks (a i) (w i) (f i)) :=
  (Gen.savePair (p.add p) v).pipe ((Gen.keepBlock p ((Gen.advance u p).pipe v)).pipe (Gen.fuse u p))

theorem Gen.jump (u : Num s a) (b₀ : Cheap s a) (p : Num s w) (d : Cheap s w) :
    Gen s (fun i => CommonDivisor.jump (a i) (w i)) := by
  let r := Generator.repeatRule (s:=s) w (fun i => CommonDivisor.jump (a i))
  apply Gen.repeatRule p d (fun i => CommonDivisor.jump (a i))
  · exact Gen.leaf (u.base r) (b₀.base r)
  intro _ ih
  exact Gen.combineBlocks (u.step r) ((r.index d).pow (r.short d)).double ih

theorem Gen.runOdd (p : Num s w) : Gen s (fun i => CommonDivisor.runOdd (w i)) := by
  have q : Cheap s (fun i => Nat.log 2 (w i)+3) :=
    (p.bits.bump 2).weaken (fun _ => le_rfl)
  have r := p.log.bump 3
  have d := (r.pow q).double
  have k := r.bump 3
  have v := q.bump 3
  have n := Num.lit s
  have z := Gen.triple (Gen.fixed k.succ (k.pow v)) (Gen.grab p (n 0)) (Gen.grab p (n 1))
  exact z.pipe ((Gen.savePair (d.add d) (Gen.jump k v r q)).pipe
    ((Gen.applyRow d (n 1)).pipe (Gen.absWord (d.sub (n 1)) (n 0))))

end SU8.Generator
