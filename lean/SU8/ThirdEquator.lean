import SU8.OutputPair
import SU8.RightCommon

/-! Read the two transverse entries in a common frame. The
entry of a perpendicular unit axis has modulus one. -/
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
def transverse (U H : Single) := cov U H 1 0

theorem bare_of (a : Axis A) (h : Vec H) (p : trace (H * A) = 0) :
    let U := freeBasis A
    cov U H = bare (transverse U H) := by
  have u := un_of_su (free_su A)
  have d := (free_eq a.1.1 (axis_un a) a.1.2).symm
  obtain ⟨b,r⟩ := RightPlane.perpendicular h p u d
  have t : cov (freeBasis A) H = bare b := by
    rw [cov,r,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show (freeBasis A)ᴴ * freeBasis A = 1 from u,Matrix.one_mul,Matrix.mul_assoc,
      show (freeBasis A)ᴴ * freeBasis A = 1 from u,Matrix.mul_one]
  dsimp only [transverse]
  rw [t]
  rfl

theorem unit_transverse {b : ℂ} (h : Axis (bare b)) : ‖b‖ = 1 := by
  have e := h.2
  simp [bare,det_fin_two] at e
  have g : Complex.normSq b = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
    exact e
  rw [← Complex.sq_norm] at g
  nlinarith [norm_nonneg b]

def eqPhase (U H : Single) := argument (transverse U H)

theorem eqPhase_ok (a : Axis A) (h : Axis H) (p : trace (H * A) = 0) :
    let U := freeBasis A
    cov U H = eqAxis (eqPhase U H) := by
  have t := bare_of a h.1 p
  have x := axis_cov (un_of_su (free_su A)) h
  rw [t] at x
  have e := recover_argument (transverse (freeBasis A) H)
  rw [unit_transverse x,Complex.ofReal_one,mul_one] at e
  dsimp only [eqAxis,eqPhase]
  rw [e,t]
  rfl

end SU8.ThirdLayer
