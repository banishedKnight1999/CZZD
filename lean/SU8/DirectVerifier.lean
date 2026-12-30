import SU8.MaterializeGate
import SU8.RootWork

/-! Recompute the certificate numerator using the materialized Gaussian matrix and
the saved integers. There are no real arithmetic operations in this function. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
open SU8.Reply SU8.VerificationCost

def computed (R : Input) (w : Code p) :=
  let a := materialize w
  let v := saved p R
  let f := fun i j : Fin 8 =>
    ((unitGrid p:G)*a.num i j - (a.den:G)*v i j).norm
  let x := (unitBound p ^ 2 * ∑ i, ∑ j, f i j).toNat
  let y := ((a.den*unitGrid p)^2).toNat
  roundedRoot x y * 2^27 + 140

theorem computed_eq (R : Input) (w : Code p) : computed R w = numerator R w := by
  rw [computed,materialize_eq]
  rfl

theorem computed_ratio (R : Input) (w : Code p) :
    (computed R w:ℚ)/2^(p+44) = check R w := by
  rw [computed_eq,fraction]

end SU8.IntegerVerifier
