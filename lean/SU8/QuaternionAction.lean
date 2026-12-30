import SU8.AxialFormula
import SU8.LeftConjugate

/-! Identify the tensor action with left and right quaternion
multiplication. The image of the identity determines the left factor
once the right factor is fixed. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def vec (X : Single) : P → ℂ := fun p => (X * pauliY) p.1 p.2
def asSingle (x : P → ℂ) : Single := fun i j => x (i,j)
def image (T : Pair) (X : Single) := asSingle (T *ᵥ vec X) * pauliY

theorem pauli_square : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY,Matrix.mul_apply,Fin.sum_univ_two]

theorem local_action {B' : Single} (hb : B' ∈ SU B) (A X : Single) :
    image (A ⊗ₖ B') X = A * X * B'ᴴ := by
  have a : asSingle ((A ⊗ₖ B') *ᵥ vec X) = A * (X * pauliY) * B'ᵀ := by
    ext i j
    simp only [asSingle,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,vec,
      Matrix.mul_apply,transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [image,a,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc pauliY,LeftBorder.spin_dual hb,Matrix.mul_assoc B'ᴴ,
    pauli_square,Matrix.mul_one]

def imaginaryQ (x : V 3) := quat 0 (x 0) (x 1) (x 2)
def relative (T : Pair) (x : V 3) := (image T 1)ᴴ * image T (imaginaryQ x)

theorem local_relative {A B' : Single} (ha : A ∈ SU B) (hb : B' ∈ SU B) (x : V 3) :
    relative (A ⊗ₖ B') x = B' * imaginaryQ x * B'ᴴ := by
  rw [relative,local_action hb,local_action hb,Matrix.mul_one,conjTranspose_mul,
    conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc B' Aᴴ,show Aᴴ*A=1 from Sectors.un_of_su ha,Matrix.mul_one]

set_option maxHeartbeats 3000000 in
theorem rotate_image (r : Rv) (x : V 3) :
    quatW r * imaginaryQ x * (quatW r)ᴴ = imaginaryQ (rot r *ᵥ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [imaginaryQ,quatW,quat,spin,Complex.star_def,Matrix.mul_apply,Fin.sum_univ_two,
      rot,orth,mulVec,dotProduct,Fin.sum_univ_three,pow_two] <;> ring

end SU8.QuaternionLift
