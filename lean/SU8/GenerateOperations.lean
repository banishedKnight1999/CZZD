import SU8.GenerateDivision
import SU8.GenerateGCD
import SU8.TreeSheet

/-! Every operation in the register language has a finite generator, including the
multiplier, quotient and gcd. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
open SU8.Program
variable {k j : ℕ} {l t : Family s}
theorem Gen.kernel (p : Num s w) (o : Op) :
    Gen s (fun i => Board.kernel (w i) o) := by
  have z := Num.lit s 0
  cases o with
  | plus => exact Gen.unit .plus p z z
  | sub => exact Gen.unit .minus p z z
  | mul => exact Gen.product p
  | div => exact Gen.quotient p
  | gcd => exact Gen.gcdSheet p
  | le => exact Gen.unit .cmp p z z
  | table t => exact Gen.truth p t
  | exp => exact Gen.exponent p
  | log => exact Gen.logarithm p

theorem Gen.primitive (p : Num s w) (o : Op) :
    Gen s (fun i => Board.primitive (w i) o) :=
  Gen.crop p (Gen.kernel p o)

theorem Gen.stack (v : Gen s f) (q : Gen s g) (p : Gen s h) (x : Gen s l) (y : Gen s t) :
    Gen s (fun i => Board.stack (f i) (g i) (h i) (l i) (t i)) :=
  v.pair (q.pair (p.pair (x.pair y)))

theorem Gen.start (u : Num s a) (k j : ℕ) (v : Gen s f) (p : Gen s g) (q : Gen s h) :
    Gen s (fun i => Board.start ⟨a i,k⟩ j (f i) (g i) (h i)) := by
  have d := Num.lit s j
  exact Gen.stack (Gen.node s (Board.const 1 0)) p q v
    (Gen.many (z:=fun i => Board.grab (k*a i)) d (Gen.grab ((u.prefix k).each _) d.idx))

theorem Gen.tick (u : Num s a) (k j : ℕ) (p : Gen s f) (q : Gen s g) (z : Num s w) :
    Gen s (fun i => Board.tick ⟨a i,k⟩ j (f i) (g i) (w i)) := by
  have l := u.prefix k
  have n := Gen.fixed l z.succ
  have m := Num.lit s
  have t := Gen.grab l (m 3)
  have v := Gen.leq l n t
  have r := Gen.many (z:=fun i j => Board.grab (k*a i) (j+4)) (m j)
    (Gen.grab (l.each _) ((m j).idx.bump 4))
  exact Gen.stack n (Gen.mux l v p (Gen.grab l (m 1))) (Gen.mux l v q (Gen.grab l (m 2))) t r

end SU8.Generator
