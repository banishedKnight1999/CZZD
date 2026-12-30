import SU8.CodeWord
import SU8.Reply

/-! The operator-norm promise controls the certificate for every
possible target consistent with the input. Add the costs of the proxy,
the regularizing perturbation and the nine rows separately. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open scoped Matrix.L2OpNorm

theorem budget_total (h : 1 ≤ p) :
    geometricBound p + eta p / 65536 + eta p / 4096 + 1170/grid p + 1/scale p <
      0.263 * eta p := by
  rw [show 1170 / grid p = 1170 * (1/grid p) by ring, inv_grid,inv_scale]
  linarith only [direct_rounding_bound p h,eta_pos p]

theorem strong_verifier {R : Reply.Input} {U V X W : Mat8}
    (hp : 1 ≤ p) (h : ‖Reply.asMatrix R-U‖ ≤ 1/2^(p+37))
    (a : F (V-U) < eta p / 4096) (b : F (X-V) < eta p / 65536)
    (c : F (W-X) ≤ geometricBound p) :
    let r := Encoding.bound p (Reply.asMatrix R) W
    ‖W-U‖ ≤ r ∧ r < 0.263 * eta p ∧ r < eta p := by
  obtain ⟨lo,hi⟩ := verifier p _ _ W h
  have g : Encoding.bound p (Reply.asMatrix R) W < 0.263 * eta p := by
    linarith only [a,b,c,F_tri W X V,F_tri W V U,hi,budget_total hp]
  exact ⟨lo,g,by linarith only [g,eta_pos p]⟩

end SU8.Rounding
