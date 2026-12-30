import SU8.CubicColumns
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The Sylvester matrix becomes block triangular after multiplication
by the cleared column transformation. No hypothesis on specializations,
degrees of g or the discriminant is used for this identity. -/
open Matrix Finset SU8.Elimination
noncomputable section
namespace SU8.CubicColumns
variable {R : Type} [CommRing R] {m : ℕ}
set_option maxHeartbeats 1400000

abbrev plane (m : ℕ) := finSumFinEquiv (m:=m) (n:=3)
def cut (m : ℕ) (b g : ℕ → R) :=
  ((syl 3 m b g)*(transform m b)).submatrix (plane m) (plane m)

theorem upper_zero (m : ℕ) (b g : ℕ → R) : (cut m b g).toBlocks₁₂ = 0 := by
  ext i j
  simp only [cut,toBlocks₁₂,of_apply,submatrix_apply,plane,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,mul_apply,syl,show (Fin.castAdd 3 i).val = i.val from rfl,i.isLt,if_true,low,zero_apply]
  rw [row_action (n:=m+3) (s:=i.val) (d:=3) (by omega) b (fun t => col m b t j)]
  exact vanishes b i.isLt j

theorem bottom (m : ℕ) (b g : ℕ → R) : (cut m b g).toBlocks₂₂ = (tailBlock m b g)ᵀ := by
  ext i j
  simp only [cut,toBlocks₂₂,of_apply,submatrix_apply,plane,finSumFinEquiv_apply_right,
    mul_apply,syl,show (Fin.natAdd m i).val = m+i.val from rfl,not_lt.mpr (Nat.le_add_right m i.val),if_false,
    Nat.add_sub_cancel_left,low,transpose_apply,tailBlock]
  exact row_action (s:=i.val) (d:=m) (n:=m+3) (by omega) g (fun t => col m b t j)

theorem left_entry (b g : ℕ → R) (i j : Fin m) :
    (cut m b g).toBlocks₁₁ i j = Elimination.row 3 b i.val (j.val+3) := by
  simp only [cut,toBlocks₁₁,of_apply,submatrix_apply,plane,finSumFinEquiv_apply_left,
    mul_apply,syl,show (Fin.castAdd 3 i).val = i.val from rfl,i.isLt,if_true,high]
  rw [sum_eq_single (⟨j.val+3,by omega⟩ : Fin (m+3))]
  · simp
  · intro k _ h
    rw [if_neg (show k.val ≠ j.val+3 from fun e => h (Fin.ext e)),mul_zero]
  · simp

theorem left_det (m : ℕ) (b g : ℕ → R) : (cut m b g).toBlocks₁₁.det = b 3^m := by
  have h : (cut m b g).toBlocks₁₁.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    rw [left_entry,Elimination.row,if_neg (by omega)]
  rw [det_of_lowerTriangular _ h]
  simp [left_entry,Elimination.row]

theorem identity (m : ℕ) (b g : ℕ → R) :
    (syl 3 m b g).det * (transform m b).det = b 3^m * (tailBlock m b g).det := by
  have e : (cut m b g).det = (syl 3 m b g * transform m b).det :=
    det_submatrix_equiv_self _ _
  rw [← det_mul,← e]
  conv_lhs => rw [← fromBlocks_toBlocks (cut m b g)]
  rw [upper_zero,det_fromBlocks_zero₁₂,left_det,bottom,det_transpose]

variable {K : Type} [Field K]

theorem invertible (m : ℕ) {b : ℕ → K} (hb : b 3 ≠ 0) : (transform m b).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,h₁⟩ := exists_mulVec_eq_zero_iff.mpr h
  have split (i : Fin (m+3)) :
      (∑ j : Fin m, (if i.val = j.val+3 then (1:K) else 0) * v (Fin.castAdd 3 j)) +
      (∑ j : Fin 3, col m b i.val j * v (Fin.natAdd m j)) = 0 := by
    have hh := congrFun h₁ i
    simpa only [mulVec,dotProduct,Fin.sum_univ_add,high,low,Pi.zero_apply] using hh
  have t (i : Fin 3) : v (Fin.natAdd m i) = 0 := by
    have hh := split (⟨i.val,by omega⟩ : Fin (m+3))
    have ht (j : Fin m) : i.val ≠ j.val+3 := by omega
    simp only [initial,ht,if_false,zero_mul,sum_const_zero,zero_add,ite_mul] at hh
    have w : b 3^(m+2) * v (Fin.natAdd m i) = 0 := by simpa using hh
    exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ hb)
  have k (i : Fin m) : v (Fin.castAdd 3 i) = 0 := by
    have hh := split (⟨i.val+3,by omega⟩ : Fin (m+3))
    simpa [t,ite_mul,Fin.val_inj] using hh
  apply hv
  funext i
  obtain ⟨j,rfl⟩ := (plane m).surjective i
  cases j with
  | inl u => exact k u
  | inr u => exact t u

end SU8.CubicColumns
