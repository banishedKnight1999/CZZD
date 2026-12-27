import SU8.SectorLayer

/-! # The negative branch in (7.15)–(7.17) -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

def iY : M := !![0,1;-1,0]

theorem su_fx : fx ∈ SU B := by
  apply spin_su
  apply Complex.ext
  · simp [Complex.star_def]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  · simp [Complex.star_def]

theorem iy_swap {A : M} (ha : A ∈ SU B) : bar A * iY = iY * A := by
  rw [spin_form ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bar,iY,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]

theorem iy_fx : iY * fx = fx * rotZ imaginary := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fx,spin,iY,rotZ,imaginary,pick,Complex.star_def,Matrix.mul_apply,Fin.sum_univ_two]

theorem tensor_shift {A : M} (ha : A ∈ SU B) (B' : M) :
    bar (A ⊗ₖ B') * (iY ⊗ₖ (1:M)) = (iY ⊗ₖ (1:M)) * (A ⊗ₖ bar B') := by
  rw [bar,transpose_tensor,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  exact congrArg (fun V : M => V ⊗ₖ bar B') (iy_swap ha)

theorem iy_zz (o : Circle) :
    bar (zz2 o) * (iY ⊗ₖ (1:M)) = (iY ⊗ₖ (1:M)) * zz2 o := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [bar,zz2,diagonal_transpose,diagonal_conjTranspose,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [iY,kroneckerMap_apply,Complex.star_def,Matrix.one_apply]

theorem iz_zz (o : Circle) :
    (rotZ imaginary ⊗ₖ (1:M)) * zz2 o = zz2 o * (rotZ imaginary ⊗ₖ (1:M)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [zz2,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [rotZ,kroneckerMap_apply,diagonal_apply,Matrix.one_apply] <;> ring

theorem iy_sy (k : Circle) :
    bar (sy k) * (iY ⊗ₖ (1:M)) = (iY ⊗ₖ (1:M)) * sy k := by
  have h : bar (1:M) = 1 := by simp [bar]
  rw [sy,bar_mul,bar_mul,Matrix.mul_assoc,tensor_shift (su_adj su_fx),h,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (bar (zz2 k)),iy_zz,
    ← Matrix.mul_assoc,tensor_shift su_fx,h]
  simp only [Matrix.mul_assoc]

theorem transform_minus {H : M} (hH : H ∈ SU B) (m o r n k : Circle) :
    bar (transform H m o r n k) * (iY ⊗ₖ (1:M)) =
      (fx ⊗ₖ y m) * zz2 o * ((rotZ imaginary * H) ⊗ₖ ((rotZ r)ᴴ * y n)) * sy k := by
  have he : (iY ⊗ₖ (1:M)) * (fx ⊗ₖ y m) = (fx ⊗ₖ y m) * (rotZ imaginary ⊗ₖ (1:M)) := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,iy_fx]
  rw [transform,bar_mul,bar_mul,bar_mul,Matrix.mul_assoc,iy_sy,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (bar (H ⊗ₖ _)),tensor_shift hH,bar_mul,
      bar_z,bar_y,← Matrix.mul_assoc,Matrix.mul_assoc _ (bar (zz2 o)),iy_zz,
      ← Matrix.mul_assoc,tensor_shift su_fx,bar_y,he,Matrix.mul_assoc _ _ (zz2 o),iz_zz,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (rotZ imaginary ⊗ₖ (1:M)),
      ← mul_kronecker_mul,Matrix.one_mul]

end SU8.Sectors
