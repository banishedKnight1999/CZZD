import SU8.GenerateJump
import SU8.DivisorCircuit

/-! Generate the entire integer gcd circuit, including the common factor,
conditional permutation and zero-input case. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.CommonDivisor
variable {l t : Family s}
theorem Gen.common (p : Num s w) : Gen s (fun i => CommonDivisor.common (w i)) :=
  Gen.leq p.succ (Gen.add p (Gen.grab p (Num.lit s 0)) (Gen.grab p (Num.lit s 1)))
    (Gen.node s (Board.const 1 0))

theorem Gen.shiftBoth (p : Num s w) (u : Num s a) (v : Num s b) :
    Gen s (fun i => CommonDivisor.shiftBoth (w i) (a i) (b i)) := by
  have x := Gen.common v
  have k := Num.lit s
  have z := Gen.grab u (k 2)
  exact Gen.triple (Gen.mux p x (Gen.copy p (k 0) v) (Gen.grab p (k 0)))
    (Gen.mux p x (Gen.copy p (k 1) v) (Gen.grab p (k 1))) (Gen.mux u x (Gen.left u v z) z)

theorem Gen.strip (p : Num s w) (u : Num s a) (v : Num s b) (e : Cheap s b) :
    Gen s (fun i => CommonDivisor.strip (w i) (a i) (b i)) := by
  let r := Generator.repeatRule (s:=s) b (fun i => CommonDivisor.strip (w i) (a i))
  apply Gen.repeatRule v e (fun i => CommonDivisor.strip (w i) (a i))
  · have k := Num.lit r.base
    exact Gen.triple (Gen.grab (p.base r) (k 0)) (Gen.grab (p.base r) (k 1))
      (Gen.grab (u.base r) (k 2))
  intro _ ih
  exact (Gen.shiftBoth (p.step r) (u.step r) ((r.index e).pow (r.short e))).pipe ih

theorem Gen.reducePair (p : Num s w) : Gen s (fun i => CommonDivisor.reducePair (w i)) := by
  have x := Gen.triple (Gen.grab p (Num.lit s 0)) (Gen.grab p (Num.lit s 1))
    (Gen.node s (Board.const 1 1))
  exact x.pipe (Gen.strip p p.double p.length p.bits)

theorem Gen.complete (p : Num s w) : Gen s (fun i => CommonDivisor.complete (w i)) := by
  have x := Gen.grab p (Num.lit s 0)
  have y := Gen.grab p (Num.lit s 1)
  have t := Gen.node s evenFirst
  have r := (Gen.mux p t y x).pair (Gen.mux p t x y)
  exact Gen.mul p.double (r.pipe (Gen.runOdd p)) (Gen.grab p.double (Num.lit _ 2))

theorem Gen.gcdSheet (p : Num s w) : Gen s (fun i => CommonDivisor.gcdSheet (w i)) :=
  Gen.mux p (Gen.common p) (Gen.node s (Board.const 1 0))
    ((Gen.reducePair p).pipe (Gen.complete p))

end SU8.Generator
