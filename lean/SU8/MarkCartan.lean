import SU8.MarkLocal
import SU8.MarkPhase

/-! The determinant criterion (7.3). The original complex compression,
including the real-part operation in the marker, is used throughout. -/
noncomputable section
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Cartan SU8.CenterBridge SU8.Word
open scoped Kronecker ComplexConjugate
namespace SU8.MarkCartan

theorem lift_adj (A : R3) : (lift3 A)ᴴ = lift3 Aᵀ := by
  ext i j
  change star (A j i : ℂ) = (A j i : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal]

theorem lift_inj : Function.Injective lift3 := by
  intro A B' h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun X : M3 => X i j) h)

theorem pc_quat {A : Single} (ha : A ∈ SU B) (r : Rv) :
    pc (A ⊗ₖ quatW r) = lift3 (rot r) := by
  simpa only [Matrix.mul_one,pc_one] using pc_left_quat ha r 1

theorem pc_left {A B' : Single} (ha : A ∈ SU B) (hb : B' ∈ SU B) (X : Pair) :
    pc ((A ⊗ₖ B') * X) = pc (A ⊗ₖ B') * pc X := by
  obtain ⟨r,_,rfl⟩ := quatW_exists hb
  rw [pc_left_quat ha,pc_quat ha]

theorem adj_su {A : Single} (ha : A ∈ SU B) : Aᴴ ∈ SU B := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at ha ⊢
  rw [conjTranspose_conjTranspose,det_conjTranspose,ha.2,star_one]
  exact ⟨Matrix.mul_eq_one_comm.mp ha.1,rfl⟩

theorem pc_right {A B' : Single} (ha : A ∈ SU B) (hb : B' ∈ SU B) (X : Pair) :
    pc (X * (A ⊗ₖ B')) = pc X * pc (A ⊗ₖ B') := by
  have ht : (A ⊗ₖ B')ᴴ = Aᴴ ⊗ₖ B'ᴴ := by
    ext i j
    simp only [conjTranspose_apply, kroneckerMap_apply, StarMul.star_mul]
    rw [mul_comm]
  apply Matrix.conjTranspose_injective
  rw [← pc_adj,conjTranspose_mul,conjTranspose_mul,← pc_adj,← pc_adj,ht,
    pc_left (adj_su ha) (adj_su hb)]

theorem pc_orth {A B' : Single} (ha : A ∈ SU B) (hb : B' ∈ SU B) :
    ∃ L : R3, pc (A ⊗ₖ B') = lift3 L ∧ L * Lᵀ = 1 := by
  have h := tensor_su ha hb
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  obtain ⟨r,_,hr⟩ := quatW_exists hb
  have he : pc (A ⊗ₖ B') = lift3 (rot r) := by rw [hr,pc_quat ha]
  refine ⟨rot r,he,lift_inj ?_⟩
  rw [map_mul,map_one,← lift_adj,← he,← pc_adj,← pc_left ha hb,
    Matrix.mul_eq_one_comm.mp h.1,pc_one]

theorem gram_real (A : R3) : gramDiff (lift3 A) = A * Aᵀ - Aᵀ * A := by
  unfold gramDiff
  rw [lift_adj,← map_mul,← map_mul,← map_sub]
  ext i j
  exact Complex.ofReal_re _

theorem rotated_gram {L R : R3} (hl : L * Lᵀ = 1) (hr : R * Rᵀ = 1)
    (c : Fin 3 → ℝ) :
    R * gramDiff (lift3 (L * diagonal c * R)) * L =
      (R * L) * diagonal (fun i => c i ^ 2) - diagonal (fun i => c i ^ 2) * (R * L) := by
  have hl' := Matrix.mul_eq_one_comm.mp hl
  have he : diagonal (fun i => c i ^ 2) = diagonal c * diagonal c := by
    simp only [diagonal_mul_diagonal,pow_two]
  rw [gram_real,he,transpose_mul,transpose_mul,diagonal_transpose,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc R Rᵀ,← Matrix.mul_assoc Lᵀ L,hl',hr,
    Matrix.one_mul,Matrix.mul_one]

theorem vec_unit {r : Rv} (h : unitVec r) :
    r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 = 1 := by
  simpa only [unitVec,Fin.sum_univ_four,pow_two] using h

theorem rot_det {r : Rv} (h : unitVec r) : (rot r).det = 1 := by
  calc
    _ = (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2)^3 := by
      simp [det_fin_three,rot,orth]
      ring
    _ = _ := by rw [vec_unit h,one_pow]

theorem comm_det (r : Rv) (d : Fin 3 → ℝ) :
    (rot r * diagonal d - diagonal d * rot r).det =
      Junction.commDet (r 0) (r 1) (r 2) (r 3) (d 0) (d 1) (d 2) := by
  simp only [det_fin_three,Matrix.sub_apply,mul_diagonal,diagonal_mul]
  simp [rot,orth,Junction.commDet,Junction.detOff]
  ring

theorem marker_comm {L₁ L₂ R₁ R₂ : Single} {x y z : S1} {X : M4} {r : Rv}
    (hl : L₁ ∈ SU B) (hl₂ : L₂ ∈ SU B) (hr : R₁ ∈ SU B) (hr₂ : R₂ ∈ SU B)
    (he : pairGate X = (L₁ ⊗ₖ L₂) * central x y z * (R₁ ⊗ₖ R₂))
    (hu : unitVec r) (hq : R₂ * L₂ = quatW r) :
    F AxisTheorem.generators X =
      Junction.commDet (r 0) (r 1) (r 2) (r 3)
        ((x.val^2).re^2) ((y.val^2).re^2) ((z.val^2).re^2) := by
  obtain ⟨L,hL,hl'⟩ := pc_orth hl hl₂
  obtain ⟨R,hR,hr'⟩ := pc_orth hr hr₂
  have hh : R * L = rot r := by
    apply lift_inj
    rw [map_mul,← hR,← hL,← pc_left hr hr₂,← mul_kronecker_mul,hq,
      pc_quat ((SU B).mul_mem hr hl)]
  have hd : R.det * L.det = 1 := by rw [← det_mul,hh,rot_det hu]
  have ht := congrArg Matrix.det (rotated_gram hl' hr' (cosines x y z))
  rw [hh,comm_det,det_mul,det_mul,mul_right_comm,hd,one_mul] at ht
  rw [F,N_pair,he,pc_right hr hr₂,pc_left hl hl₂,hL,hR,pc_central,← map_mul,← map_mul]
  exact ht

/-- Signed strengthening of (7.3) in the fixed generator order. -/
theorem marker_formula {L₁ L₂ R₁ R₂ : Single} {x y z : S1} {X : M4} {r : Rv}
    (hl : L₁ ∈ SU B) (hl₂ : L₂ ∈ SU B) (hr : R₁ ∈ SU B) (hr₂ : R₂ ∈ SU B)
    (he : pairGate X = (L₁ ⊗ₖ L₂) * central x y z * (R₁ ⊗ₖ R₂))
    (hu : unitVec r) (hq : R₂ * L₂ = quatW r) :
    F AxisTheorem.generators X =
      16 * r 0 * r 1 * r 2 * r 3 *
        ((x.val^2).re^2 - (y.val^2).re^2) *
        ((x.val^2).re^2 - (z.val^2).re^2) *
        ((y.val^2).re^2 - (z.val^2).re^2) :=
  (marker_comm hl hl₂ hr hr₂ he hu hq).trans (Junction.commDet_factor _ _ _ _ _ _ _ (vec_unit hu))

/-- No divisions and no regularity assumptions in the exhaustive alternative. -/
theorem marker_cases {L₁ L₂ R₁ R₂ : Single} {x y z : S1} {X : M4}
    (hl : L₁ ∈ SU B) (hl₂ : L₂ ∈ SU B) (hr : R₁ ∈ SU B) (hr₂ : R₂ ∈ SU B)
    (he : pairGate X = (L₁ ⊗ₖ L₂) * central x y z * (R₁ ⊗ₖ R₂))
    (hf : F AxisTheorem.generators X = 0) :
    ∃ r : Rv, unitVec r ∧ R₂ * L₂ = quatW r ∧
      (r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 ∨ r 3 = 0 ∨
      (x.val^2).re^2 = (y.val^2).re^2 ∨ (x.val^2).re^2 = (z.val^2).re^2 ∨
      (y.val^2).re^2 = (z.val^2).re^2) := by
  obtain ⟨r,hu,hq⟩ := quatW_exists ((SU B).mul_mem hr₂ hl₂)
  exact ⟨r,hu,hq,Junction.marker_cases _ _ _ _ _ _ _ (vec_unit hu)
    ((marker_comm hl hl₂ hr hr₂ he hu hq).symm.trans hf)⟩

end SU8.MarkCartan
