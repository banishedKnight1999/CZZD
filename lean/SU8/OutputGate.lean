import SU8.CoupledChoice
import SU8.BoundarySandwich

/-! Implement the selected axes using one free and one
prescribed meridian, and remove the full imaginary part. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
def xi (K : Pair) (η : Circle) := longitude (mat (nAxis K η) 0 1)
def incline (K : Pair) (η : Circle) := pitch (xi K η) (mat (nAxis K η))
def tilt (K : Pair) (η : Circle) := pitch η (mat (mAxis K η))
def gate (K : Pair) (η : Circle) :=
  twist (xi K η) η (incline K η) (tilt K η) (pulse K η)
def endPair (K : Pair) (η : Circle) := (gate K η)ᴴ * K * (gate K η)ᴴ

theorem gate_unit (K : Pair) (η : Circle) : gate K η ∈ SU P := su_twist _ _ _ _ _

theorem incline_ok (K : Pair) (η : Circle) :
    mat (nAxis K η) = basis (xi K η) (incline K η) * pauliZ *
      (basis (xi K η) (incline K η))ᴴ := by
  have h := unit_mat (nAxis_unit K η)
  exact free_eq h.1.1 (axis_un h) h.1.2

theorem tilt_ok (K : Pair) (η : Circle) :
    mat (mAxis K η) = basis η (tilt K η) * pauliZ * (basis η (tilt K η))ᴴ :=
  at_pole (mAxis_unit K η) (second_unit_axis _ _).2

theorem gate_eq (K : Pair) (η : Circle) :
    (gate K η)ᴴ = recoil (generator K η) (pulse K η) := by
  have e : gate K η = ((pulse K η).val.re:ℂ) • (1:Pair) +
      (((pulse K η).val.im:ℂ)*Complex.I) • generator K η := by
    rw [gate,twist,zz_spin,interaction,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,(twoBasis_unit _ _ _ _).right,
      twoBasis,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,generator,tensor,
      ← incline_ok,← tilt_ok]
  rw [e]
  simp [recoil,conjTranspose_smul,Complex.star_def,generator,tensor_adj_eq,sub_eq_add_neg]

theorem removal (h : Form K) (η : Circle) :
    endPair K η = remain (generator K η) (realPart K) (whole K) (pulse K η) := by
  rw [endPair,gate_eq]
  have r : K = realPart K + Complex.I • whole K := h.restore
  conv_lhs => lhs;rhs;rw [r]
  exact eliminate (generator_sq K η) (central h η).1 (cancel_choice h η)

theorem result (h : Form K) (η : Circle) :
    (endPair K η)ᴴ = endPair K η ∧ (endPair K η).trace=0 := by
  rw [removal h]
  exact ⟨remain_herm (tensor_adj_eq _ _) h.herm (whole_adj h) (central h η).1 _,
    remain_trace (generator_sq _ _) h.traceless (central h η).2 _⟩

end SU8.OutputBoundary
