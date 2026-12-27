import SU8.SymPairCases

/-! # Lemma 7.1 and the spin-symmetric pair

The diagonal equation is checked in the magic basis. Since both local
matrices are real there, the adjoint diagonal satisfies the same equation.
All matrices in the conclusion are in computational coordinates.
-/
open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

theorem toPair_adj (T : M4) : (toPair T)ᴴ = toPair Tᴴ := by
  simp only [toPair,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem toPair_injective : Function.Injective toPair := by
  have h : Function.LeftInverse toBell toPair := by
    intro T
    rw [toBell,toPair,← Matrix.mul_assoc,← Matrix.mul_assoc,magic_gram,Matrix.one_mul,
      Matrix.mul_assoc,magic_gram,Matrix.mul_one]
  exact h.injective

theorem central_un (x y z : S1) : Un (central x y z) := by
  have hd : Un (diagonal (signs x y z)) := by
    rw [diag_un]
    intro i
    fin_cases i <;> simp [signs,norm_mul,x.property,y.property,z.property]
  rw [Un,← central_exact,toPair_adj,← pair_mul,
    show (diagonal (signs x y z))ᴴ * diagonal (signs x y z) = 1 from hd,
    toPair,Matrix.mul_one,magic_cogram]

set_option maxHeartbeats 1300000 in
theorem central_sym (x y z : S1) : (central x y z)ᵀ = central x y z := by
  rw [← central_exact]
  generalize signs x y z = d
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [transpose_apply]
  simp only [toPair,Matrix.mul_apply,Fin.sum_univ_four,mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [magic,base,Complex.star_def]

theorem table_real (a b c d e f g h : ℝ) :
    (table a b c d e f g h)ᴴ = (table a b c d e f g h)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [table,Complex.star_def]

theorem adjoint_switch {E F : Single} (hE : E ∈ SU B) (hF : F ∈ SU B)
    {d : Fin 4 → ℂ} (h : (E ⊗ₖ F) * toPair (diagonal d) =
                         toPair (diagonal d) * (E ⊗ₖ F)ᵀ) :
    (E ⊗ₖ F) * (toPair (diagonal d))ᴴ = (toPair (diagonal d))ᴴ * (E ⊗ₖ F)ᵀ := by
  obtain ⟨u,_,rfl⟩ := quatW_exists hE
  obtain ⟨v,_,rfl⟩ := quatW_exists hF
  have ht : (quatW u ⊗ₖ quatW v)ᵀ = (quatW u)ᵀ ⊗ₖ (quatW v)ᵀ := rfl
  rw [ht,quatW,quatW,quat_transpose,quat_transpose,← table_eq,← table_eq,
    ← pair_mul,← pair_mul] at h
  have eq := congrArg (fun W : M4 => (Wᴴ)ᵀ) (toPair_injective h)
  dsimp only at eq
  rw [conjTranspose_mul,conjTranspose_mul,table_real,table_real,
    transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
    show ((diagonal d)ᴴ)ᵀ = (diagonal d)ᴴ by
      change (diagonal d)ᵀᴴ = (diagonal d)ᴴ
      rw [diagonal_transpose]] at eq
  rw [ht,quatW,quatW,quat_transpose,quat_transpose,← table_eq,← table_eq,
    toPair_adj,← pair_mul,← pair_mul,eq]

end SU8.SymPair
