import SU8.Global
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Existence of a reference CSD of an arbitrary complex unitary of order eight.
After diagonalizing the first Gram matrix, complete the nonzero vectors
independently on both sides. This does not need distinct singular values.
The final right quotient is obtained from the invariant first-column projection.
-/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace SU8.CSD

abbrev Vec := EuclideanSpace ℂ (Fin 4)

def col (X : M4) (i : Fin 4) : Vec :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm (Xᵀ i)

theorem col_inner (X : M4) (i j : Fin 4) :
    ⟪col X i, col X j⟫_ℂ = (Xᴴ * X) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem gram_nonneg_at (X : M4) (i : Fin 4) : 0 ≤ ((Xᴴ * X) i i).re := by
  rw [← col_inner]
  exact (show 0 ≤ RCLike.re ⟪col X i, col X i⟫_ℂ from
    by rw [← InnerProductSpace.norm_sq_eq_re_inner]; exact sq_nonneg _)

/-- All columns with strictly nonzero length can be retained, while zero columns
are filled with vectors from their orthogonal complement. -/
theorem complete_columns (X : M4) (c : Fin 4 → ℝ)
    (hg : Xᴴ * X = diagonal (fun i => ((c i : ℂ)^2))) :
    ∃ A : M4, Un A ∧ X = A * diagonal (fun i => (c i : ℂ)) := by
  let S : Set (Fin 4) := {i | c i ≠ 0}
  let a : Fin 4 → Vec := fun i => (c i : ℂ)⁻¹ • col X i
  have hn : Orthonormal ℂ (S.restrict a) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(c i.val : ℂ)⁻¹ • col X i.val, (c j.val : ℂ)⁻¹ • col X j.val⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, col_inner, hg, map_inv₀, Complex.conj_ofReal]
    by_cases eq : i = j
    · subst j
      have hh : c i.val ≠ 0 := i.property
      have hz : (c i.val : ℂ) ≠ 0 := by exact_mod_cast hh
      rw [diagonal_apply_eq, if_pos rfl]
      field_simp
      rw [sq]
    · have hh : i.val ≠ j.val := fun h => eq (Subtype.ext h)
      rw [diagonal_apply_ne _ hh, if_neg eq, mul_zero, mul_zero]
  obtain ⟨b,hb⟩ := hn.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let A : M4 := fun i j => b j i
  refine ⟨A, ?_, ?_⟩
  · unfold Un
    ext i j
    rw [← col_inner, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp b.orthonormal i j)
  · ext i j
    rw [Matrix.mul_diagonal]
    by_cases h : c j = 0
    · have hz : col X j = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        rw [col_inner,hg,diagonal_apply_eq,h]
        norm_num
      have he := congrArg (fun v : Vec => v i) hz
      rw [h, Complex.ofReal_zero, mul_zero]
      exact he
    · have hz : (c j : ℂ) ≠ 0 := by exact_mod_cast h
      change X i j = b j i * (c j : ℂ)
      rw [hb j h]
      change X i j = ((c j : ℂ)⁻¹ * X i j) * (c j : ℂ)
      field_simp

/-- The two Gram matrices have a simultaneous unitary diagonalization, even when
one is singular, as their sum is the identity. -/
theorem paired_gram (X Y : M4) (h : Xᴴ * X + Yᴴ * Y = 1) :
    ∃ (W : M4) (t : Fin 4 → ℝ), Un W ∧ (∀ i, t i ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (X * W)ᴴ * (X * W) = diagonal (fun i => (Real.cos (t i) : ℂ)^2) ∧
      (Y * W)ᴴ * (Y * W) = diagonal (fun i => (Real.sin (t i) : ℂ)^2) := by
  let hx := Matrix.isHermitian_transpose_mul_self X
  let W : M4 := hx.eigenvectorUnitary
  let e := hx.eigenvalues
  have hw : Un W := Matrix.mem_unitaryGroup_iff'.mp hx.eigenvectorUnitary.2
  have gx : (X * W)ᴴ * (X * W) = diagonal (fun i => (e i : ℂ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ Xᴴ X]
    exact hx.star_mul_self_mul_eq_diagonal
  have gy : (Y * W)ᴴ * (Y * W) = diagonal (fun i => ((1 - e i : ℝ) : ℂ)) := by
    have ht : (X*W)ᴴ * (X*W) + (Y*W)ᴴ * (Y*W) = 1 := by
      have he := congrArg (fun M : M4 => Wᴴ * M * W) h
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, show Wᴴ * W = 1 from hw,
        Matrix.mul_assoc] at he
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using he
    rw [gx] at ht
    rw [eq_sub_of_add_eq' ht]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, diagonal_apply]
  have hlo (i : Fin 4) : 0 ≤ e i := by
    have hh := gram_nonneg_at (X * W) i
    rwa [gx, diagonal_apply_eq, Complex.ofReal_re] at hh
  have hhi (i : Fin 4) : 0 ≤ 1 - e i := by
    have hh := gram_nonneg_at (Y * W) i
    rwa [gy, diagonal_apply_eq, Complex.ofReal_re] at hh
  let t := fun i => Real.arccos (Real.sqrt (e i))
  refine ⟨W, t, hw, fun i => ⟨Real.arccos_nonneg _,
    Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩, ?_, ?_⟩
  · rw [gx]
    apply congrArg (fun v : Fin 4 → ℂ => diagonal v)
    funext i
    have hle := Real.sqrt_le_one.mpr (sub_nonneg.mp (hhi i))
    have hge : -1 ≤ Real.sqrt (e i) := by linarith [Real.sqrt_nonneg (e i)]
    dsimp [t]
    rw [Real.cos_arccos hge hle, ← Complex.ofReal_pow, Real.sq_sqrt (hlo i)]
  · rw [gy]
    apply congrArg (fun v : Fin 4 → ℂ => diagonal v)
    funext i
    dsimp [t]
    rw [Real.sin_arccos, Real.sq_sqrt (hlo i), ← Complex.ofReal_pow, Real.sq_sqrt (hhi i)]


theorem gram_permute (V : M4) (σ : Equiv.Perm (Fin 4)) :
    (V.submatrix id σ)ᴴ * V.submatrix id σ = (Vᴴ * V).submatrix σ σ :=
  Matrix.submatrix_mul_equiv Vᴴ V σ (Equiv.refl (Fin 4)) σ

theorem permute_columns (X W : M4) (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → ℝ)
    (hg : (X * W)ᴴ * (X * W) = diagonal (fun i => (c i : ℂ)^2)) :
    ∃ A : M4, Un A ∧ X * W.submatrix id σ = A * diagonal (fun i => (c (σ i) : ℂ)) := by
  apply complete_columns _ (c ∘ σ)
  have hs : X * W.submatrix id σ = (X * W).submatrix id σ :=
    Matrix.submatrix_mul_equiv X W id (Equiv.refl (Fin 4)) σ
  rw [hs, gram_permute, hg, submatrix_diagonal _ _ σ.injective]
  rfl

/-- Sort the four angles by a common permutation. Ties do not constrain the
choice of basis within the repeated eigenspaces. -/
theorem first_pair (X Y : M4) (h : Xᴴ * X + Yᴴ * Y = 1) :
    ∃ (u : Angles) (A B W : M4), Un A ∧ Un B ∧ Un W ∧
      X * W = A * diagonal (fun i => (Real.cos (Ang u i) : ℂ)) ∧
      Y * W = B * diagonal (fun i => (Real.sin (Ang u i) : ℂ)) := by
  obtain ⟨W,t,hw,bnd,gx,gy⟩ := paired_gram X Y h
  let σ := Tuple.sort t
  let r := t ∘ σ
  have hm : Monotone r := Tuple.monotone_sort t
  let u : Angles := ⟨r 0, r 1, r 2, r 3, (bnd _).1, hm (by decide), hm (by decide),
    hm (by decide), (bnd _).2⟩
  have hur : Ang u = r := by funext i; fin_cases i <;> rfl
  obtain ⟨A, ha, hX⟩ := permute_columns X W σ (Real.cos ∘ t) gx
  obtain ⟨B, hb, hY⟩ := permute_columns Y W σ (Real.sin ∘ t) gy
  have hw' : Un (W.submatrix id σ) := by
    unfold Un
    rw [gram_permute, show Wᴴ * W = 1 from hw, submatrix_one_equiv]
  refine ⟨u,A,B,_,ha,hb,hw',?_⟩
  rw [hur]
  exact ⟨hX,hY⟩


def proj : M8 := diag2 (1 : M4) 0

theorem obs_proj {U : M8} (hu : Un U) :
    obs U + 1 = (U * proj) * (U * proj)ᴴ + (U * proj) * (U * proj)ᴴ := by
  have hz : (Z : M8) + 1 = proj + proj := by
    unfold Z proj diag2
    rw [← fromBlocks_one, fromBlocks_add, fromBlocks_add]
    simp
  have hh : proj * projᴴ = proj := by
    simp [proj, diag2, fromBlocks_multiply, fromBlocks_conjTranspose]
  have he : (U * proj) * (U * proj)ᴴ = U * proj * Uᴴ := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U proj projᴴ, hh]
  rw [he]
  calc
    _ = U * (Z + 1) * Uᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu.right]
      rfl
    _ = _ := by rw [hz, Matrix.mul_add, Matrix.add_mul]

theorem reference_cs (u : Angles) :
    CS (diagonal fun i => (Real.cos (Ang u i) : ℂ))
      (diagonal fun i => (Real.sin (Ang u i) : ℂ)) := by
  have bnd (i : Fin 4) : 0 ≤ Ang u i ∧ Ang u i ≤ Real.pi/2 := by
    fin_cases i <;> simp [Ang] <;> constructor <;> linarith [u.h0,u.h1,u.h2,u.h3,u.h4]
  apply cs_diagonal (Real.cos ∘ Ang u) (Real.sin ∘ Ang u)
  · intro i
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(bnd i).1,Real.pi_pos],(bnd i).2⟩
  · intro i
    exact Real.sin_nonneg_of_mem_Icc ⟨(bnd i).1, by linarith [(bnd i).2,Real.pi_pos]⟩
  · intro i
    exact Real.cos_sq_add_sin_sq _

/-- Compare the first block columns only. Unitarity then forces the remaining
right quotient to be block diagonal. -/
theorem obs_match {X Y L R W A B C S : M4} (hu : Un (fromBlocks X L Y R))
    (hv : Un (diag2 A B * core C S)) (hw : Un W)
    (hx : X * W = A * C) (hy : Y * W = B * S) :
    obs (fromBlocks X L Y R) = obs (diag2 A B * core C S) := by
  have hi : Un (1 : M4) := by simp [Un]
  have hp : fromBlocks X L Y R * diag2 W 1 * proj = diag2 A B * core C S * proj := by
    simp [proj, diag2, core, fromBlocks_multiply, hx, hy]
  rw [← obs_right_diag _ hw hi]
  apply add_right_cancel (b := (1 : M8))
  rw [obs_proj (hu.mul (diag_unitary.mpr ⟨hw,hi⟩)), obs_proj hv, hp]

/-- A reference CSD for each 8 × 8 complex unitary. The angles lie in the
closed first quadrant and are weakly increasing. No rank, simplicity or
genericity condition is needed. -/
theorem exists_csd (U : M8) (hu : Un U) :
    ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = diag2 A B * core (diagonal (fun i => (Real.cos (Ang u i) : ℂ)))
        (diagonal (fun i => (Real.sin (Ang u i) : ℂ))) * diag2 P Q := by
  rw [← fromBlocks_toBlocks U] at hu ⊢
  have h := hu
  unfold Un at h
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  obtain ⟨u,A,B,W,ha,hb,hw,hx,hy⟩ := first_pair _ _ h.1
  have hv := (diag_unitary.mpr ⟨ha,hb⟩).mul (reference_cs u).unitary
  obtain ⟨P,Q,hp,hq,hf⟩ := right_quotient hu hv (obs_match hu hv hw hx hy)
  exact ⟨u,A,B,P,Q,ha,hb,hp,hq,hf⟩

end SU8.CSD

