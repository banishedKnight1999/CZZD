import SU8.QuatLift

/-! # Two local factors in the magic basis

This table is the real map q ↦ A q B†.  It makes the support check for
Lemma 7.1 finite, even when a Cartan circle is real or purely imaginary.
-/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

def table (a b c d e f g h : ℝ) : M4 :=
  !![↑(a*e+b*f+c*g+d*h), ↑(a*f-b*e+c*h-d*g), ↑(a*g-b*h-c*e+d*f), ↑(a*h+b*g-c*f-d*e);
     ↑(-a*f+b*e+c*h-d*g), ↑(a*e+b*f-c*g-d*h), ↑(a*h+b*g+c*f+d*e), ↑(-a*g+b*h-c*e+d*f);
     ↑(-a*g-b*h+c*e+d*f), ↑(-a*h+b*g+c*f-d*e), ↑(a*e-b*f+c*g-d*h), ↑(a*f+b*e+c*h+d*g);
     ↑(-a*h+b*g-c*f+d*e), ↑(a*g+b*h+c*e+d*f), ↑(-a*f-b*e+c*h+d*g), ↑(a*e-b*f-c*g+d*h)]

set_option maxHeartbeats 2500000 in
theorem table_eq (a b c d e f g h : ℝ) :
    toPair (table a b c d e f g h) = quat a b c d ⊗ₖ quat e f g h := by
  have hm : (quat a b c d ⊗ₖ quat e f g h) * base = base * table a b c d e f g h := by
    ext ⟨i,j⟩ k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_two,
        base, table, quat, spin, kroneckerMap_apply, Complex.star_def] <;> ring
  have hg : (quat a b c d ⊗ₖ quat e f g h) * magic = magic * table a b c d e f g h := by
    rw [magic, Matrix.mul_smul, Matrix.smul_mul, hm]
  rw [toPair, ← hg, Matrix.mul_assoc, magic_cogram, Matrix.mul_one]

theorem quat_transpose (a b c d : ℝ) :
    (quat a b c d)ᵀ = quat a b (-c) d := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat, spin, Complex.star_def] <;> ring

theorem y_zero (r : Rv) (e f g h : ℝ)
    (hy : r 2 * e - r 3 * f + r 0 * g + r 1 * h = 0) :
    (quatW r * quat e f g h)ᵀ = quatW r * quat e f g h := by
  have ha : (quatW r * quat e f g h) 0 1 = (quatW r * quat e f g h) 1 0 := by
    apply Complex.ext
    · simp [Matrix.mul_apply,Fin.sum_univ_two,quatW,quat,spin,Complex.star_def]
      linear_combination 2 * hy
    · simp [Matrix.mul_apply,Fin.sum_univ_two,quatW,quat,spin,Complex.star_def]
      ring
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact ha.symm
  · exact ha
  · rfl

def Prepared (r : Rv) (D : Fin 4 → ℂ) : Prop :=
  ∃ E F : Single, E ∈ SU B ∧ F ∈ SU B ∧ (quatW r * F)ᵀ = quatW r * F ∧
    (E ⊗ₖ F) * toPair (diagonal D) = toPair (diagonal D) * (E ⊗ₖ F)ᵀ

theorem prepare {r : Rv} {D : Fin 4 → ℂ} (a b c d e f g h : ℝ)
    (h₁ : a^2 + b^2 + c^2 + d^2 = 1) (h₂ : e^2 + f^2 + g^2 + h^2 = 1)
    (hy : r 2 * e - r 3 * f + r 0 * g + r 1 * h = 0)
    (he : table a b c d e f g h * diagonal D = diagonal D * table a b (-c) d e f (-g) h) :
    Prepared r D := by
  refine ⟨_,_,quat_su a b c d h₁,quat_su e f g h h₂,y_zero r e f g h hy,?_⟩
  have ht : (quat a b c d ⊗ₖ quat e f g h)ᵀ = (quat a b c d)ᵀ ⊗ₖ (quat e f g h)ᵀ := rfl
  rw [ht,quat_transpose,quat_transpose,← table_eq,← table_eq,← pair_mul,← pair_mul,he]

end SU8.SymPair
