import SU8.PauliCosts

/-! Remove the scalar part and take the positive direction of
the Pauli vector. The first column belongs to the positive sector. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
variable {x y : V 3} {H U : Single}
def mean (H : Single) : ℂ := trace H / 2
def remainder (H : Single) := H - mean H • (1:Single)
def central (H : Single) := vec (remainder H)
def directionBasis (H : Single) := freeBasis (mat (normalized (central H)))
def spectrum (H : Single) : B → ℂ :=
  ![mean H + (len (central H):ℂ),mean H - (len (central H):ℂ)]

theorem traceless (a : Hᴴ=H) : Vec (remainder H) := by
  have h := trace_conjTranspose H
  rw [a] at h
  constructor
  · rw [remainder,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,a,
      mean,star_div₀,← h,star_ofNat]
  rw [remainder,mean,trace_sub,trace_smul,smul_eq_mul,tr2 (1:Single)]
  simp;ring

theorem central_ne (a : Hᴴ=H) (b : ¬ Sc H) : central H ≠ 0 := by
  intro h
  have c : mat (central H) = remainder H := vec_eq (traceless a)
  have z : mat (0:V 3) = 0 := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [mat,sigma]
  rw [h,z] at c
  exact b ⟨_,sub_eq_zero.mp c.symm⟩

theorem direction_special (H : Single) : directionBasis H ∈ SU B := free_su _

theorem spectrum_diag (a : Hᴴ=H) (b : ¬ Sc H) :
    cov (directionBasis H) H = diagonal (spectrum H) := by
  have v := unit_mat (normalized_unit (central_ne a b))
  have e := free_diag v.1.1 (axis_un v) v.1.2
  have z : H = mean H • (1:Single) + (len (central H):ℂ) • mat (normalized (central H)) := by
    rw [← factor,central,vec_eq (traceless a),remainder,add_sub_cancel]
  apply (congrArg (cov (directionBasis H)) z).trans
  have u : (directionBasis H)ᴴ * directionBasis H = 1 := uu (direction_special H)
  have k : cov (directionBasis H) (mat (normalized (central H))) = pauliZ := e
  unfold cov at k
  simp only [cov,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,u,k]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal_apply,spectrum,pauliZ,sub_eq_add_neg]

theorem distinct_spectrum (a : Hᴴ=H) (b : ¬ Sc H) : spectrum H 0 ≠ spectrum H 1 := by
  intro h
  have e : (len (central H):ℂ) = 0 := by
    simp [spectrum] at h
    linear_combination h/2
  exact (len_pos (central_ne a b)).ne' (Complex.ofReal_eq_zero.mp e)

end SU8.PauliVector
