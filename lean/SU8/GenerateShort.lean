import SU8.SimpleRecursion
import SU8.SmallMultiplier

/-! At the fixed schoolbook cutoff the recursion count is bounded. The generator
creates the partial products one bit at a time. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.short (p : Num s a) (u : Num s b) (v : Cheap s b) :
    Gen s (fun i => Board.short (a i) (b i)) := by
  let r := Generator.repeatRule (s:=s) b (fun i j => Board.short (a i) j)
  apply Gen.repeatRule u v (fun i j => Board.short (a i) j)
  · exact Gen.fixed (Num.lit r.base 1) (Num.lit r.base 0)
  intro _ ih
  have l := Num.lit r.step
  have z := p.step r
  have j := r.index v
  have t := Gen.mux z (Gen.grab (l 1) (l 1)) (Gen.grab z (l 0)) (Gen.fixed z (l 0))
  have w := ih.call (Gen.grab z (l 0)) (Gen.copy j (l 1) (l 1))
  exact Gen.add (z.add j).succ t (Gen.left (z.add j) (l 1) w)

theorem Num.prefix (k : ℕ) (p : Num s a) : Num s (fun i => k*a i) := (Num.lit s k).mul p

theorem Num.bump (p : Num s a) (k : ℕ) : Num s (fun i => a i+k) := p.add (Num.lit s k)

theorem Cheap.bump (p : Cheap s a) (k : ℕ) : Cheap s (fun i => a i+k) :=
  p.add (Cheap.lit s k)

theorem Cheap.prefix (k : ℕ) (p : Cheap s a) : Cheap s (fun i => k*a i) :=
  (Cheap.lit s k).mul p

end SU8.Generator
