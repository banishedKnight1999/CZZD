import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The 63 residual equations in (13.1)

All matrix statements retain phase. Indices are zero-based. The near-identity
hypothesis is needed only on diagonal entries, a strictly weaker requirement
than an operator norm bound on the entire matrix.
-/

namespace SU8.Phase
open Matrix Complex
open scoped ComplexConjugate Matrix
noncomputable section

abbrev Q := Fin 8
abbrev Mat := Matrix Q Q ℂ

/-- Seven differences of imaginary parts and the real and imaginary parts
of the 28 entries below the diagonal. -/
def zeroResidual (M : Mat) : Prop :=
  (∀ i : Fin 7, (M i.castSucc i.castSucc).im - (M 7 7).im = 0) ∧
  ∀ i j : Q, j < i → (M i j).re = 0 ∧ (M i j).im = 0

def near (M : Mat) : Prop := ∀ i, ‖M i i - 1‖ < 1/2

/-- An upper triangular unitary is diagonal. The inverse is upper triangular,
and also the adjoint, so all entries above the diagonal vanish as well. -/
theorem triangular_unitary (M : Mat) (hu : M * Mᴴ = 1)
    (ht : M.BlockTriangular id) : M = diagonal (fun i => M i i) := by
  letI := invertibleOfRightInverse M Mᴴ hu
  have ha := blockTriangular_inv_of_blockTriangular ht
  rw [inv_eq_right_inv hu] at ha
  ext i j
  rcases lt_trichotomy i j with hij|hij|hij
  · rw [diagonal_apply_ne _ hij.ne]
    have h : Mᴴ j i = 0 := ha hij
    simpa using h
  · subst j; simp
  · rw [diagonal_apply_ne _ hij.ne']
    exact ht hij

theorem diag_norm (M : Mat) (hu : M * Mᴴ = 1)
    (hd : M = diagonal (fun i => M i i)) (i : Q) :
    (M i i).re^2 + (M i i).im^2 = 1 := by
  have h := congrArg (fun A : Mat => A i i) hu
  change (M * Mᴴ) i i = (1:Mat) i i at h
  rw [hd, mul_apply] at h
  simp [conjTranspose_apply, diagonal_apply] at h
  have h' := congrArg Complex.re h
  simp [Complex.mul_re] at h'
  nlinarith

theorem real_bound (z : ℂ) (h : ‖z - 1‖ < 1/2) : 1/2 < z.re := by
  have ht := (Complex.abs_re_le_norm (z-1)).trans_lt h
  simp only [sub_re, one_re] at ht
  linarith [(abs_lt.mp ht).1]

/-- A purely algebraic separation of the eight scalar phases in the open
radius-1/2 disk. No numerical trigonometric estimate is used. -/
theorem phase_separation (z : ℂ) (h : ‖z - 1‖ < 1/2) (h8 : z^8 = 1) :
    z = 1 := by
  have hr := real_bound z h
  have hi := (Complex.abs_im_le_norm (z-1)).trans_lt h
  simp only [sub_im, one_im, sub_zero] at hi
  have hs : 0 < (z^2).re := by
    rw [sq, mul_re]
    obtain ⟨a,b⟩ := abs_lt.mp hi
    nlinarith
  have h4 : z^4 = 1 := by
    have h8' : (z^4)^2 = 1 := by rw [← pow_mul]; exact h8
    rcases sq_eq_one_iff.mp h8' with h4|h4
    · exact h4
    · have h4' : (z^2)^2 = -1 := by rw [← pow_mul]; exact h4
      generalize z^2 = w at h4' hs
      have hre := congrArg Complex.re h4'
      have him := congrArg Complex.im h4'
      simp [sq, mul_re] at hre
      simp [sq, mul_im] at him
      have hz : w.im = 0 := by
        have hp : w.re * w.im = 0 := by linarith
        exact (mul_eq_zero.mp hp).resolve_left hs.ne'
      rw [hz] at hre
      nlinarith
  have h2 : z^2 = 1 := by
    have h4' : (z^2)^2 = 1 := by rw [← pow_mul]; exact h4
    rcases sq_eq_one_iff.mp h4' with hh|hh
    · exact hh
    · rw [hh] at hs
      norm_num at hs
  rcases sq_eq_one_iff.mp h2 with hh|hh
  · exact hh
  · rw [hh] at hr
    norm_num at hr

/-- Residual zero forces one common scalar on the diagonal. -/
theorem common_phase (M : Mat) (hu : M * Mᴴ = 1) (hn : near M)
    (hg : zeroResidual M) : M = diagonal (fun _ => M 7 7) := by
  have ht : M.BlockTriangular id := by
    intro i j hij
    exact Complex.ext (hg.2 i j hij).1 (hg.2 i j hij).2
  have hd := triangular_unitary M hu ht
  have hs := diag_norm M hu hd
  have him (i : Q) : (M i i).im = (M 7 7).im := by
    exact Fin.lastCases (motive := fun k : Q => (M k k).im = (M 7 7).im)
      (by rfl) (fun j => sub_eq_zero.mp (hg.1 j)) i
  suffices hf : (fun i => M i i) = (fun _ => M 7 7) by
    exact hd.trans (congrArg diagonal hf)
  funext i
  have hi := hs i
  rw [him i] at hi
  apply Complex.ext _ (him i)
  have h1 := real_bound _ (hn i)
  have h2 := real_bound _ (hn 7)
  nlinarith [hs 7]

theorem scalar_det {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    (diagonal (fun _ : ι => z)).det = z ^ Fintype.card ι := by
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]

def detOne {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  M.det = 1

/-- The local equivalence of (13.1) under the stated special-unitary
and neighborhood conditions. -/
theorem residual_iff (M : Mat) (hu : M * Mᴴ = 1) (hdet : detOne M)
    (hn : near M) : zeroResidual M ↔ M = 1 := by
  constructor
  · intro hg
    unfold detOne at hdet
    have hd := common_phase M hu hn hg
    have hdet' := (congrArg (fun A : Mat => A.det) hd).symm.trans hdet
    have h8a := (scalar_det (ι := Q) (M 7 7)).symm.trans hdet'
    have h8 : (M 7 7)^8 = 1 := by simpa [Q] using h8a
    exact hd.trans (by rw [phase_separation _ (hn 7) h8, diagonal_one])
  · rintro rfl
    constructor
    · intro i; simp
    · intro i j h
      rw [Matrix.one_apply_ne h.ne']
      simp

/-- The operator-distance condition, in its squared action on all vectors.
All coordinates are complex. -/
def opBound (M : Mat) (d : ℝ) : Prop :=
  ∀ v : Q → ℂ, ∑ i, Complex.normSq (((M-1) *ᵥ v) i) ≤
    d^2 * ∑ i, Complex.normSq (v i)

theorem op_implies_near (M : Mat) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1/2)
    (hop : opBound M d) : near M := by
  intro i
  let v : Q → ℂ := fun j => if j = i then 1 else 0
  have ht : (∑ k, Complex.normSq (v k)) = 1 := by simp [v]
  have hx : ((M-1) *ᵥ v) i = M i i - 1 := by
    simp [Matrix.mulVec, dotProduct, v]
  have hs := Finset.single_le_sum
    (f := fun k => Complex.normSq (((M-1) *ᵥ v) k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have hb := hs.trans (hop v)
  dsimp only at hb
  rw [ht, hx, mul_one, normSq_eq_norm_sq] at hb
  exact ((sq_le_sq₀ (norm_nonneg _) hd).mp hb).trans_lt hd'

theorem det_relative {ι : Type} [Fintype ι] [DecidableEq ι]
    (U W : Matrix ι ι ℂ) (du : U.det = 1) (dw : W.det = 1) :
    detOne (Uᴴ * W) := by
  unfold detOne
  rw [Matrix.det_mul, Matrix.det_conjTranspose, du, dw, star_one, one_mul]

/-- Equation (13.1) is equivalent to the full target equation on the
prescribed neighborhood. Neither simplicity nor an eigenbasis is required. -/
theorem target_iff (U W : Mat) (hu : U * Uᴴ = 1) (hw : W * Wᴴ = 1)
    (du : U.det = 1) (dw : W.det = 1) (d : ℝ) (hd : 0 ≤ d) (hsmall : d < 1/2)
    (hn : opBound (Uᴴ * W) d) :
    zeroResidual (Uᴴ * W) ↔ W = U := by
  have hi : Uᴴ * U = 1 := Matrix.mul_eq_one_comm.mp hu
  have hm : Uᴴ * W * (Uᴴ * W)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W, hw, Matrix.one_mul, hi]
  have hdet := det_relative U W du dw
  rw [residual_iff (Uᴴ * W) hm hdet (op_implies_near (Uᴴ * W) d hd hsmall hn)]
  constructor
  · intro h
    have he := congrArg (fun A : Mat => U * A) h
    change U * (Uᴴ * W) = U * 1 at he
    rwa [← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_one] at he
  · intro h
    rw [h, hi]

/-- The same argument applies uniformly to each point of a parameter box
once a common operator bound and exact unitarity and determinant are known. -/
theorem transfer_unique {X : Type} (box : Set X) (U : Mat) (W : X → Mat)
    (hu : U * Uᴴ = 1) (du : U.det = 1)
    (hw : ∀ x ∈ box, W x * (W x)ᴴ = 1) (dw : ∀ x ∈ box, (W x).det = 1)
    (d : ℝ) (hd : 0 ≤ d) (hsmall : d < 1/2)
    (hn : ∀ x ∈ box, opBound (Uᴴ * W x) d)
    (hz : ∃! x, x ∈ box ∧ zeroResidual (Uᴴ * W x)) :
    ∃! x, x ∈ box ∧ W x = U := by
  have h (x : X) (hx : x ∈ box) := target_iff U (W x) hu (hw x hx) du (dw x hx)
    d hd hsmall (hn x hx)
  obtain ⟨x, ⟨hx, hres⟩, hun⟩ := hz
  refine ⟨x, ⟨hx, (h x hx).mp hres⟩, ?_⟩
  rintro y ⟨hy, hyU⟩
  exact hun y ⟨hy, (h y hy).mpr hyU⟩

/-- A triangular indexing of the residual components. -/
abbrev Idx := Fin 7 ⊕ (Σ i : Fin 8, Fin i.val × Bool)

theorem component_count : Fintype.card Idx = 63 := by
  simp [Idx, Fintype.card_sigma, Fin.sum_univ_succ]

def components (M : Mat) : Idx → ℝ
  | .inl i => (M i.castSucc i.castSucc).im - (M 7 7).im
  | .inr ⟨i,j,b⟩ =>
    let k : Fin 8 := ⟨j.val, j.isLt.trans i.isLt⟩
    if b then (M i k).im else (M i k).re

theorem components_iff (M : Mat) : components M = 0 ↔ zeroResidual M := by
  constructor
  · intro h
    constructor
    · intro i
      exact congrFun h (.inl i)
    · intro i j hj
      let k : Fin i.val := ⟨j.val, hj⟩
      exact ⟨congrFun h (.inr ⟨i,k,false⟩), congrFun h (.inr ⟨i,k,true⟩)⟩
  · intro h
    funext idx
    rcases idx with i|⟨i,j,b⟩
    · exact h.1 i
    · have h' := h.2 i ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt
      cases b
      · exact h'.1
      · exact h'.2

/-- Equation (13.1) packed into the same real vector type used in SU8.Box.
The choice of bijection only fixes a coordinate order. -/
def residual (M : Mat) (i : Fin 63) : ℝ :=
  components M ((Fintype.equivFinOfCardEq component_count).symm i)

theorem residual_vector_iff (M : Mat) : residual M = 0 ↔ zeroResidual M := by
  rw [← components_iff]
  constructor
  · intro h
    funext j
    obtain ⟨i,hi⟩ := (Fintype.equivFinOfCardEq component_count).symm.surjective j
    rw [← hi]
    exact congrFun h i
  · intro h
    funext i
    simp [residual, h]

/-- Pass from the conclusion of the normalized box theorem with this
residual to uniqueness for the matrix equation, preserving scalar phase. -/
theorem local_unique_target (box : Set (Fin 63 → ℝ)) (U : Mat)
    (W : (Fin 63 → ℝ) → Mat) (hu : U * Uᴴ = 1) (du : U.det = 1)
    (hw : ∀ x ∈ box, W x * (W x)ᴴ = 1) (dw : ∀ x ∈ box, (W x).det = 1)
    (d : ℝ) (hd : 0 ≤ d) (hsmall : d < 1/2)
    (hn : ∀ x ∈ box, opBound (Uᴴ * W x) d)
    (hz : ∃! x, x ∈ box ∧ residual (Uᴴ * W x) = 0) :
    ∃! x, x ∈ box ∧ W x = U := by
  apply transfer_unique box U W hu du hw dw d hd hsmall hn
  simpa only [residual_vector_iff] using hz

end
end SU8.Phase

