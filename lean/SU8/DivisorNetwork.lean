import SU8.DivisorCircuit
import SU8.SheetRun

/-! Implement gcd on existing operand wires, without an auxiliary input. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
open SU8.BitNetwork
variable {I : Type} {u : Bank I} {a b : I → ℕ}

theorem gcd_run (hn : 1 ≤ n) (ha : Word u a) (hb : Word u b)
    (fa : Fits n a) (fb : Fits n b) :
    ∃ v, Run u (gcdSheet n).fee v ∧ Word v (fun x => Nat.gcd (a x) (b x)) := by
  let r : I → Bus := fun x j => if j=0 then a x else b x
  have z : Words u r := by
    intro j
    by_cases e : j=0
    · simp only [r,if_pos e];exact ha
    simp only [r,if_neg e];exact hb
  obtain ⟨v,h,p⟩ := (gcdSheet n).build z
  have l : (fun x => (gcdSheet n).run (r x) 0) = fun x => Nat.gcd (a x) (b x) :=
    funext fun x => gcdSheet_eval (t:=r x) hn (fa x) (fb x)
  exact ⟨v,h,l ▸ p 0⟩

end SU8.CommonDivisor
