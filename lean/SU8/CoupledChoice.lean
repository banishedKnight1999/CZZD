import SU8.RemoveImaginary
import SU8.OutputLatitude

/-! Both branches of the construction meet the conditions for
eliminating the imaginary part. No division by a vanishing coefficient is used. -/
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
def mAxis (K : Pair) (η : Circle) := second (imaginary K) η
def nAxis (K : Pair) (η : Circle) :=
  primary (realPart K) (imaginary K) (scalar K) (mAxis K η)
def pulse (K : Pair) (η : Circle) :=
  lambda (realPart K) (imaginary K) (scalar K) (mAxis K η)
def generator (K : Pair) (η : Circle) := tensor (nAxis K η) (mAxis K η)
def whole (K : Pair) := imag (imaginary K) (scalar K)

theorem mAxis_unit (K : Pair) (η : Circle) : mAxis K η ⬝ᵥ mAxis K η = 1 :=
  (second_unit_axis _ _).1
theorem nAxis_unit (K : Pair) (η : Circle) : nAxis K η ⬝ᵥ nAxis K η = 1 :=
  primary_unit _ _ _ _
theorem generator_sq (K : Pair) (η : Circle) : generator K η * generator K η = 1 :=
  tensor_sq (nAxis_unit K η) (mAxis_unit K η)

theorem whole_adj (h : Form K) : (whole K)ᴴ = whole K := by
  obtain ⟨x,y,e⟩ := h.one
  simp [whole,imag,e,tensor_adj_eq,conjTranspose_smul,Complex.star_def]

theorem cancel_choice (h : Form K) (η : Circle) :
    cancels (generator K η) (realPart K) (whole K) (pulse K η) := by
  unfold generator pulse whole nAxis
  by_cases z : imaginary K=0
  · rw [z]
    exact cancel_zero (h.vanishes z) _ _
  exact cancel_pair h.one z (h.planes z) (second_perp z η) _

theorem central (h : Form K) (η : Circle) :
    generator K η * whole K = whole K * generator K η ∧
      trace (generator K η * whole K) = 0 := by
  have b : generator K η * imaginary K = imaginary K * generator K η ∧
      trace (generator K η * imaginary K) = 0 := by
    by_cases z : imaginary K=0
    · simp [z]
    have r : nAxis K η ⬝ᵥ rowDir (imaginary K) = 0 :=
      (dotProduct_comm _ _).trans (constraints z _ _ _).1
    have s : mAxis K η ⬝ᵥ rightDir (imaginary K) = 0 :=
      (dotProduct_comm _ _).trans (second_perp z η)
    have u := scaled h.one
    have g : generator K η * joint (imaginary K) = joint (imaginary K) * generator K η :=
      tensor_comm r s
    have t : trace (generator K η * joint (imaginary K)) = 0 := by
      rw [generator,joint,tensor_dot,r];simp
    rw [u,Matrix.mul_smul,Matrix.smul_mul,trace_smul,t,smul_zero]
    exact ⟨congrArg _ g,rfl⟩
  rw [whole,imag,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,trace_add,trace_smul,b.2,show trace (generator K η) = 0 from
    tensor_tr _ _,smul_zero,zero_add,b.1]
  exact ⟨rfl,rfl⟩

end SU8.OutputBoundary
