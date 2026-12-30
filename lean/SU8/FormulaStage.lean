import SU8.GridStage
import SU8.BoxCandidates
import SU8.SeparationBits

/-! Fixed lists of elimination formulas and the two coordinate
grids obtained from their evaluations. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

open SU8.BitCost

theorem Z.run {ι : Type} {y : Val S (ι → ℤ)} (e : ∀ j, Z S (fun i x => y i x j))
    (f : Formula ι) : Z S (fun i x => BitCost.run (y i x) f) := by
  induction f with
  | var j => exact e j
  | unit => exact Z.const S 1
  | neg _ h => exact h.neg
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g

theorem Poly.column (h : Poly S p) (n : ℕ) (b : Bool) :
    Rows S (Z S) (fun i x => RootIsolation.column n (p i x) b) :=
  Rows.fixed (formulas n b) (fun i x => run (p i x).coeff)
    (fun f _ => Z.run (y:=fun i x => (p i x).coeff) h.coeff f)

theorem Linear.height (d : Linear S l) (n : ℕ) :
    Linear S (fun i => RootIsolation.height n (l i)) :=
  d.mul (weight (formulas n false) + weight (formulas n true))

theorem Linear.precision (d : Linear S l) (n : ℕ) :
    Linear S (fun i => SpectrumHeight.precision n (l i)) :=
  ((d.mul (SpectrumHeight.exponent n)).add (Linear.const S n)).add (Linear.const S 8)

theorem Poly.grid (h : Poly S p) (d : Linear S l) (e : Linear S k) (n : ℕ) (b : Bool) :
    Rows S (Z S) (fun i x => Newton.grid (RootIsolation.height n (l i)) (k i)
      (RootIsolation.column n (p i x) b)) :=
  (h.column n b).grid e (d.height n) (formulas n b).length (by simp [RootIsolation.column])

end SU8.Circuit
