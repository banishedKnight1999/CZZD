import SU8.MarkDiag
import SU8.QuatLift

/-! Local covariance in the manuscript's quaternion convention.
The congruence is proved before taking any real parts. -/
noncomputable section
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Cartan SU8.CenterBridge SU8.Word
open scoped Kronecker ComplexConjugate
namespace SU8.MarkCartan


/-- The sign in the skew part is fixed by the convention w + i r·σ. -/
def orth (a b c d : ℝ) : R3 :=
  !![a^2+b^2-c^2-d^2,2*(b*c+a*d),2*(b*d-a*c);
     2*(b*c-a*d),a^2-b^2+c^2-d^2,2*(c*d+a*b);
     2*(b*d+a*c),2*(c*d-a*b),a^2-b^2-c^2+d^2]

def rot (r : Rv) := orth (r 0) (r 1) (r 2) (r 3)

theorem symplectic {A : Single} (ha : A ∈ SU B) : Aᵀ * pauliY * A = pauliY := by
  have hd := (mem_specialUnitaryGroup_iff.mp ha).2
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY,Matrix.mul_apply,Fin.sum_univ_two]
  · ring
  · linear_combination -Complex.I * hd
  · linear_combination Complex.I * hd
  · ring

set_option maxHeartbeats 3000000 in
theorem conjugate_pauli (r : Rv) (i : Fin 3) :
    (quatW r)ᵀ * (pauliY * AxisTheorem.pauli i) * quatW r =
      ∑ k, (rot r i k : ℂ) • (pauliY * AxisTheorem.pauli k) := by
  rw [Fin.sum_univ_three]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;>
    simp [rot,orth,Matrix.mul_apply,Fin.sum_univ_two,quatW,quat,spin,
      Complex.star_def,pauliY,AxisTheorem.pauli,pow_two] <;> ring

theorem gen_local {A : Single} (ha : A ∈ SU B) (r : Rv) (i : Fin 3) :
    (A ⊗ₖ quatW r)ᵀ * gen i * (A ⊗ₖ quatW r) =
      ∑ k, (rot r i k : ℂ) • gen k := by
  have h : (A ⊗ₖ quatW r)ᵀ = Aᵀ ⊗ₖ (quatW r)ᵀ := rfl
  simp only [gen,h,Matrix.mul_smul,Matrix.smul_mul,← mul_kronecker_mul,
    symplectic ha,conjugate_pauli,Fin.sum_univ_three,kronecker_add,kronecker_smul,
    smul_add]
  simp only [smul_smul, mul_comm Complex.I]

theorem pc_left_quat {A : Single} (ha : A ∈ SU B) (r : Rv) (X : Pair) :
    pc ((A ⊗ₖ quatW r) * X) = lift3 (rot r) * pc X := by
  ext i j
  rw [pc,Matrix.transpose_mul]
  have h : (gen j)ᴴ * (Xᵀ * (A ⊗ₖ quatW r)ᵀ) * gen i * ((A ⊗ₖ quatW r) * X) =
      (gen j)ᴴ * Xᵀ * ((A ⊗ₖ quatW r)ᵀ * gen i * (A ⊗ₖ quatW r)) * X := by
    simp only [Matrix.mul_assoc]
  rw [h,gen_local ha]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = (rot r i k : ℂ) * ((1/4 : ℂ) * _)
  ring

end SU8.MarkCartan
