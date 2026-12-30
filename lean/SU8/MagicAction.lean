import SU8.QuaternionAction

/-! The coordinate identification uses the same column order
and scale as the magic basis of the Cartan factorization. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
theorem quaternion_vector (r : Rv) :
    vec (quatW r) = base *ᵥ (fun j => (r j:ℂ)) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [vec,quatW,quat,spin,base,mulVec,dotProduct,Fin.sum_univ_four,pauliY,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]

theorem undo_vec (X : Single) : asSingle (vec X) * pauliY = X := by
  change X * pauliY * pauliY = X
  rw [Matrix.mul_assoc,pauli_square,Matrix.mul_one]

theorem base_transport (O : SU8.Marker.M4) : toPair O * base = base * O := by
  have a : toPair O * magic = magic * O := by
    rw [toPair,Matrix.mul_assoc,magic_gram,Matrix.mul_one]
  rw [magic,Matrix.mul_smul,Matrix.smul_mul] at a
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (by positivity : (Real.sqrt 2 / 2 : ℝ) ≠ 0)) a

theorem image_transport (A : R4) (r : Rv) :
    image (toPair (embed A)) (quatW r) = quatW (A *ᵥ r) := by
  have b : embed A *ᵥ (fun j => (r j:ℂ)) = (fun j => ((A *ᵥ r) j : ℂ)) := by
    funext j
    change (∑ k, (A j k:ℂ) * r k) = ((∑ k, A j k*r k : ℝ):ℂ)
    push_cast;rfl
  rw [image,quaternion_vector,mulVec_mulVec,base_transport,← mulVec_mulVec,b,
    ← quaternion_vector,undo_vec]

end SU8.QuaternionLift
