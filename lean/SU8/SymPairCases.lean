import SU8.SymPairSupport
import SU8.SymPairPhase

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

/-- The disjunction is exactly the one obtained from the factored marker. -/
def Cases (r : Rv) (x y z : S1) : Prop :=
  r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 ∨ r 3 = 0 ∨
    (x.val ^ 2).re ^ 2 = (y.val ^ 2).re ^ 2 ∨
    (x.val ^ 2).re ^ 2 = (z.val ^ 2).re ^ 2 ∨
    (y.val ^ 2).re ^ 2 = (z.val ^ 2).re ^ 2

theorem prepare_all {r : Rv} {x y z : S1} (hc : Cases r x y z) :
    Prepared r (signs x y z) := by
  rcases hc with h|h|h|h|h|h|h
  · exact coordinate _ (Or.inl h)
  · exact coordinate _ (Or.inr (Or.inl h))
  · exact coordinate _ (Or.inr (Or.inr (Or.inl h)))
  · exact coordinate _ (Or.inr (Or.inr (Or.inr h)))
  · rcases phase_cases x y h with e|e|e|e
    · apply bell12
      change x.val * conj y.val * z.val = conj x.val * y.val * z.val
      rw [e]
    · apply bell12_neg
      change x.val * conj y.val * z.val = -(conj x.val * y.val * z.val)
      rw [e,neg_mul]
    · apply bell03
      change x.val * y.val * conj z.val = conj x.val * conj y.val * conj z.val
      rw [e]
    · apply bell03_neg
      change x.val * y.val * conj z.val = -(conj x.val * conj y.val * conj z.val)
      rw [e,neg_mul]
  · rcases phase_cases x z h with e|e|e|e
    · apply bell13
      change x.val * y.val * conj z.val = conj x.val * y.val * z.val
      linear_combination y.val * e
    · apply bell13_neg
      change x.val * y.val * conj z.val = -(conj x.val * y.val * z.val)
      linear_combination y.val * e
    · apply bell02
      change x.val * conj y.val * z.val = conj x.val * conj y.val * conj z.val
      linear_combination conj y.val * e
    · apply bell02_neg
      change x.val * conj y.val * z.val = -(conj x.val * conj y.val * conj z.val)
      linear_combination conj y.val * e
  · rcases phase_cases y z h with e|e|e|e
    · apply bell23
      change x.val * y.val * conj z.val = x.val * conj y.val * z.val
      linear_combination x.val * e
    · apply bell23_neg
      change x.val * y.val * conj z.val = -(x.val * conj y.val * z.val)
      linear_combination x.val * e
    · apply bell01
      change conj x.val * y.val * z.val = conj x.val * conj y.val * conj z.val
      linear_combination conj x.val * e
    · apply bell01_neg
      change conj x.val * y.val * z.val = -(conj x.val * conj y.val * conj z.val)
      linear_combination conj x.val * e

end SU8.SymPair
