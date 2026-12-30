import SU8.GenerateShort
import SU8.LogicSheet

/-! Both variable shifts and binary logarithms use a bounded sequence of binary
decisions. The generator emits all tests and copies. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.threshold (u : Num s w) (h : Wide s w a) :
    Gen s (fun i => Board.threshold (w i) (a i)) :=
  Gen.leq u (Gen.const u h) (Gen.grab u (Num.lit s 0))

theorem Gen.halfSelect (u : Num s w) : Gen s (fun i => Board.halfSelect (w i)) := by
  have t := Gen.threshold (u.add u) (Wide.pow u (by intro i;omega))
  have z := Num.lit s 0
  exact (Gen.mux u t (Gen.copy u z u) (Gen.grab u z)).pair
    (Gen.mux u t (Gen.fixed u u) (Gen.fixed u z))

theorem Gen.logAt (p : Num s a) (b : Cheap s a) : Gen s (fun i => Board.logAt (a i)) := by
  let r := Generator.repeatRule (s:=s) a (fun _ => Board.logAt)
  apply Gen.repeatRule p b (fun _ => Board.logAt)
  · exact Gen.fixed (Num.lit r.base 1) (Num.lit r.base 0)
  intro _ ih
  have m := (r.index b).pow (r.short b)
  exact (Gen.halfSelect m).pipe (Gen.add m ih (Gen.grab m (Num.lit _ 1)))

theorem Gen.logarithm (u : Num s w) : Gen s (fun i => Board.logarithm (w i)) :=
  Gen.logAt u.length u.bits

theorem Gen.bump (u : Num s w) : Gen s (fun i => Board.bump (w i)) := by
  have v := Gen.grab u (Num.lit s 0)
  exact Gen.mux (u.add u) (Gen.grab (Num.lit _ 1) (Num.lit _ 1)) (Gen.left u u v) v

theorem Gen.powerAt (p : Num s a) (b : Cheap s a) : Gen s (fun i => Board.powerAt (a i)) := by
  let r := Generator.repeatRule (s:=s) a (fun _ => Board.powerAt)
  apply Gen.repeatRule p b (fun _ => Board.powerAt)
  · exact Gen.fixed (Num.lit r.base 1) (Num.lit r.base 1)
  intro _ ih
  have v := r.index b
  have d := (Gen.grab v (Num.lit _ 0)).pipe ih
  have t := Gen.threshold v.succ (Wide.pow v (by intro i;omega))
  exact (d.pair t).pipe (Gen.bump (v.pow (r.short b)))

theorem Gen.exponent (u : Num s w) : Gen s (fun i => Board.exponent (w i)) :=
  Gen.mux u (Gen.threshold u (u.wide _)) (Gen.fixed (Num.lit s 1) (Num.lit s 0))
    (Gen.powerAt u.length u.bits)

theorem Gen.table (s : World) (t : Net.Table) :
    Gen s (fun _ => .unit (.lut t)) :=
  Gen.unit (.lut t) (Num.lit s 0) (Num.lit s 0) (Num.lit s 0)

theorem Gen.test (u : Num s w) (p : Gen s f) : Gen s (fun i => Board.test (w i) (f i)) := by
  have x := Gen.fixed u (Num.lit s 1)
  exact (Gen.table s _).call (Gen.leq u p x) (Gen.leq u x p)

theorem Gen.choose (u : Num s w) (e : Gen s f) (p : Gen s g) (q : Gen s h) :
    Gen s (fun i => Board.choose (w i) (f i) (g i) (h i)) :=
  Gen.mux u (Gen.test u e) p q

theorem Gen.truth (u : Num s w) (t : Net.Table) : Gen s (fun i => Board.truth (w i) t) :=
  (Gen.table s t).call (Gen.test u (Gen.grab u (Num.lit _ 0)))
    (Gen.test u (Gen.grab u (Num.lit _ 1)))

end SU8.Generator
