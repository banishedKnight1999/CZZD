import SU8.ThirdMotion
import SU8.ThirdDirection
import SU8.ThirdEquator

/-! The two previously selected meridians determine the
coupling axis and the half-angle calculation. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
def nEntry (d : Samples) := eqPhase (localFrame d) (Hn d)
def vEntry (d : Samples) := transverse (localFrame d) (vectorV d)
def zR (d : Samples) := solve (nEntry d) (vEntry d) (cR d)
def ER (d : Samples) := twist (xiL d) (etaR d) (rR d) (tR d) (zR d)

theorem nEntry_eq (d : Samples) :
    cov (localFrame d) (Hn d) = eqAxis (nEntry d) :=
  eqPhase_ok (transport_ok d).2.1 (Hn_axis d) (Hn_dot d)

theorem vEntry_eq (d : Samples) :
    cov (localFrame d) (vectorV d) = bare (vEntry d) :=
  bare_of (transport_ok d).2.1 (transport_ok d).1 (transport_ok d).2.2.2.1

theorem restore_eq {U H K : Single} (h : Un U) (b : cov U H = K) :
    U * K * Uᴴ = H := by
  rw [← b,cov,← Matrix.mul_assoc,← Matrix.mul_assoc,h.right,Matrix.one_mul,
    Matrix.mul_assoc,h.right,Matrix.mul_one]

theorem ER_special (d : Samples) : ER d ∈ SU P := su_twist _ _ _ _ _

theorem ER_eq (d : Samples) :
    let F := localFrame d ⊗ₖ basis (etaR d) (tR d)
    ER d = F * motion (nEntry d) (zR d) * Fᴴ :=
  RightPlane.realize (localFrame_unit d)
    ((restore_eq (localFrame_unit d) (nEntry_eq d)).trans (rR_eq d)) (zR d)

theorem nEntry_cost : Ok live nEntry := ((localFrame_cost.cov Hn_cost).cell 1 0).argument
theorem vEntry_cost : Ok live vEntry := (localFrame_cost.cov vectorV_cost).cell 1 0
theorem zR_cost : Ok live zR := GateRun.double_cost cR_cost (nEntry_cost.val.conj.mul vEntry_cost).im
theorem ER_cost : Ok live ER := by
  have b := (xiL_cost.basis rR_cost).kron (etaR_cost.basis tR_cost)
  exact (b.mul (GateRun.zz_cost zR_cost)).mul b.adj

end SU8.ThirdLayer
