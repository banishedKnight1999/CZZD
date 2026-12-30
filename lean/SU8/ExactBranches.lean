import SU8.CurveCoordinates
import SU8.SignalNorm
import SU8.ExceptionalTests
import SU8.ConcreteReduction

/-! The two divisibilities in Appendix C.2 give degree 294
before root isolation. -/
open SU8.Reply SU8.ProxyProgram SU8.ReducedTransfer SU8.ComplexTables
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {p : ℕ} {R : Input} {U : Proxy.M 7} {v : ExactTables.Vector} {D : ℝ}

theorem Line.germs (h : Line v) (hn : Normal v U D) :
    (system v).AnalyticModels (FourthForm.resultant (positive v)) (FourthForm.resultant (negative v)) :=
  Exceptional.Data.analytic_models (good h) (coordinates hn.reciprocal hn.nz)

theorem analytic_branches (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    let v := vector p R
    let d := system v
    d.AnalyticModels (FourthForm.resultant (positive v)) (FourthForm.resultant (negative v)) ∧
    ∀ z, Polynomial.eval z (d.Q*d.E) = 0 → ∃ r, Holomorphic.AtJoin d z r :=
  ⟨(line hu h).germs (normalized hu h),fun _ hv => Holomorphic.join (good (line hu h)) hv⟩

theorem Line.branches (h : Line v) (hn : Normal v U D) : (tables v).branches := by
  refine ⟨_,_,paired v,?_⟩
  rw [ComplexTables.p,ComplexTables.q,ComplexTables.e]
  exact (h.germs hn).orders

theorem branches (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    (source p R).branches := (line hu h).branches (normalized hu h)

theorem full_degree (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    (GridInterpolant.equation (source p R)).natDegree = 294 :=
  PolynomialProgram.degree (agrees hu h) (branches hu h)

end SU8.ExactTables
