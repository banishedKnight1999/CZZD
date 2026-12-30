import SU8.PauliTensor
import SU8.LeftParity

/-! Extract the real tensor, the imaginary scalar and the
imaginary tensor by taking the two Hermitian parts of the matrix. -/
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
def realPart (K : Pair) := (2:ℂ)⁻¹ • (K + Kᴴ)
def imagPart (K : Pair) := (Complex.I * (2:ℂ))⁻¹ • (K - Kᴴ)
def scalar (K : Pair) := K.trace.im / 4
def imaginary (K : Pair) := imagPart K - (scalar K:ℂ) • (1:Pair)
def expand (H : Pair) (t : ℝ) (Z : Pair) :=
  H + Complex.I • ((t:ℂ) • (1:Pair) + Z)

variable {t : ℝ}

theorem complex_split (a : Hᴴ = H) (b : Zᴴ = Z) :
    (expand H t Z)ᴴ = H - Complex.I • ((t:ℂ) • (1:Pair) + Z) := by
  simp [expand,conjTranspose_smul,a,b,Complex.star_def,sub_eq_add_neg]
  exact add_comm _ _

theorem real_eq (a : Hᴴ = H) (b : Zᴴ = Z) :
    realPart (expand H t Z) = H := by
  rw [realPart,complex_split a b,expand]
  module

theorem imag_eq (a : Hᴴ = H) (b : Zᴴ = Z) :
    imagPart (expand H t Z) = (t:ℂ) • (1:Pair) + Z := by
  rw [imagPart,complex_split a b,expand]
  match_scalars <;> field_simp <;> ring

theorem tr_one : trace (1:Pair) = 4 := by
  simp [trace,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem scalar_eq (a : H.trace = 0) (b : Z.trace = 0) :
    scalar (expand H t Z) = t := by
  simp [scalar,expand,trace_add,trace_smul,a,b,tr_one]

theorem parts_eq (e : K = expand H t Z)
    (a : Hᴴ = H) (b : Zᴴ = Z) (c : H.trace = 0) (d : Z.trace = 0) :
    realPart K = H ∧ scalar K = t ∧ imaginary K = Z := by
  rw [e]
  refine ⟨real_eq a b,scalar_eq c d,?_⟩
  rw [imaginary,imag_eq a b,scalar_eq c d,add_sub_cancel_left]

theorem hermitian_iff (a : Hᴴ = H) (b : Zᴴ = Z) (d : Z.trace = 0)
    (e : (expand H t Z)ᴴ = expand H t Z) : t = 0 ∧ Z = 0 := by
  have h := (imag_eq (t:=t) a b).symm
  rw [imagPart,e,sub_self,smul_zero] at h
  have r := congrArg Matrix.trace h
  rw [trace_add,d,trace_zero,trace_smul,tr_one,add_zero,smul_eq_mul] at r
  have ht : t = 0 := by
    have s : (t:ℂ) = 0 := by linear_combination r/4
    exact_mod_cast s
  exact ⟨ht,by simpa [ht] using h⟩

end SU8.OutputBoundary
