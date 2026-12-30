import SU8.DecoderWork
import SU8.IntegerEnergy

/-! Check the rational word from its signed integers and the
input. All 128 components are combined into a single integer ratio. -/
open SU8.Circuit SU8.IntegerVerifier SU8.Encoding SU8.Word
open SU8.Proxy (G)
open Matrix
open scoped Kronecker
noncomputable section
namespace SU8.VerificationCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Stage} {p : S.Shape → ℕ} {m n : ℕ} {α β : Type}
open SU8.Reply

variable {w : ∀ i, S.In i → Code (p i)} {r : Val S Input}

theorem grid_cost (u : Linear S p) : Z S (fun i _ => unitGrid (p i)) :=
  (u.add (Linear.const S 44)).integer

theorem scale_cost (u : Linear S p) : Z S (fun i _ => unitBound (p i)) :=
  (u.add (Linear.const S 17)).integer

theorem Printable.diff (h : Printable S p w) (u : Linear S p)
    (e : Reads S p r) (l j : Fin 8) :
    Gaussian S (fun i x => residual (r i x) (w i x) l j) :=
  let g := h.ready u
  ((grid_cost u).gaussian.mul (g.num l j)).sub (g.den.gaussian.mul (e.saved l j))

theorem Printable.squares (h : Printable S p w) (u : Linear S p) (e : Reads S p r) :
    Z S (fun i x => SU8.IntegerVerifier.squares (r i x) (w i x)) := by
  unfold SU8.IntegerVerifier.squares
  apply Z.sum
  intro l _
  apply Z.sum
  intro j _
  exact (h.diff u e l j).norm

theorem Printable.numerator (h : Printable S p w) (u : Linear S p) (e : Reads S p r) :
    N S (fun i x => SU8.IntegerVerifier.top (r i x) (w i x)) :=
  (((scale_cost u).pow 2).mul (h.squares u e)).plus

theorem Printable.denominator (h : Printable S p w) (u : Linear S p) :
    N S (fun i x => bottom (w i x)) :=
  (((h.ready u).den.mul (grid_cost u)).pow 2).plus

end SU8.VerificationCost
