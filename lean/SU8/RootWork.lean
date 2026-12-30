import SU8.IntegerCeiling
import SU8.ResidualWork
import SU8.SquareVerified

/-! Obtain the exact integer ceiling by division, an integer
Newton iteration with precision doubling, and an exact comparison. -/
open SU8.Circuit SU8.IntegerVerifier SU8.Encoding SU8.Word
open SU8.Proxy (G)
open Matrix
open scoped Kronecker
noncomputable section
namespace SU8.VerificationCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Stage} {p : S.Shape → ℕ} {m n : ℕ} {α β : Type}
variable {a b : Val S ℕ}

theorem round_cost (h : N S a) (g : N S b) :
    N S (fun i x => roundedRoot (a i x) (b i x)) := by
  have t := SU8.IntegerNewton.exact_cost (h.div g)
  apply (N.ite ((g.mul (t.mul t)).eq h) t (t.add (N.const S 1))).congr
  intro i x
  simp only [decide_eq_true_eq,roundedRoot,pow_two]

open SU8.Reply

variable {w : ∀ i, S.In i → Code (p i)} {r : Val S Input}

theorem Printable.tick (h : Printable S p w) (u : Linear S p) (e : Reads S p r) :
    N S (fun i x => SU8.IntegerVerifier.tick (r i x) (w i x)) :=
  round_cost (h.numerator u e) (h.denominator u)

def numerator {l : ℕ} (R : Input) (W : Code l) := tick R W * 2^27 + 140

theorem Printable.dyadic (h : Printable S p w) (u : Linear S p) (e : Reads S p r) :
    N S (fun i x => SU8.VerificationCost.numerator (r i x) (w i x)) :=
  ((h.tick u e).mul (N.const _ _)).add (N.const _ _)

theorem fraction {l : ℕ} (R : Input) (W : Code l) :
    (numerator R W:ℚ) / 2^(l+44) = check R W := by
  unfold numerator check
  push_cast
  rw [show l+44=l+17+27 by omega,pow_add (2:ℚ) (l+17)]
  ring

end SU8.VerificationCost
