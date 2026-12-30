import SU8.SheetMaker

/-! Generate transfers, arithmetic and conditional routing. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.pair (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.pair (f i) (g i)) := Gen.cat (Num.lit s 1) p q

theorem Gen.call (u : Gen s h) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.call (h i) (f i) (g i)) := (p.pair q).pipe u

theorem Gen.left (u : Num s w) (v : Num s a) (p : Gen s f) :
    Gen s (fun i => Board.left (w i) (a i) (f i)) :=
  p.pipe (Gen.unit .up u v (Num.lit s 0))

theorem Gen.right (u : Num s w) (v : Num s a) (p : Gen s f) :
    Gen s (fun i => Board.right (w i) (a i) (f i)) :=
  p.pipe (Gen.copy u (Num.lit s 0) v)

theorem Gen.crop (u : Num s w) (p : Gen s f) :
    Gen s (fun i => Board.crop (w i) (f i)) := p.pipe (Gen.grab u (Num.lit s 0))

theorem Gen.add (u : Num s w) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.add (w i) (f i) (g i)) :=
  (Gen.unit .plus u (Num.lit s 0) (Num.lit s 0)).call p q

theorem Gen.sub (u : Num s w) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.sub (w i) (f i) (g i)) :=
  (Gen.unit .minus u (Num.lit s 0) (Num.lit s 0)).call p q

theorem Gen.leq (u : Num s w) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.leq (w i) (f i) (g i)) :=
  (Gen.unit .cmp u (Num.lit s 0) (Num.lit s 0)).call p q

theorem Gen.mux (u : Num s w) (t : Gen s h) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => Board.mux (w i) (h i) (f i) (g i)) :=
  (t.pair (p.pair q)).pipe (Gen.unit .choose u (Num.lit s 0) (Num.lit s 0))

end SU8.Generator
