import SU8.SymPairCore

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

theorem su_bar {R : Single} (hr : R ∈ SU B) : (Rᵀ)ᴴ ∈ SU B := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hr ⊢
  rw [conjTranspose_conjTranspose,det_conjTranspose,det_transpose,hr.2,star_one]
  have h := congrArg Matrix.transpose hr.1
  rw [transpose_mul,transpose_one] at h
  exact ⟨h,rfl⟩

theorem tensor_bar (L R : Single) : ((L ⊗ₖ R)ᵀ)ᴴ = (Lᵀ)ᴴ ⊗ₖ (Rᵀ)ᴴ := by
  ext i j
  simp only [conjTranspose_apply,transpose_apply,kroneckerMap_apply,Complex.star_def,map_mul]

theorem symmetric_lift {L R F : Single} {r : Rv} (hr : R ∈ SU B)
    (he : R * L = quatW r) (h : (quatW r * F)ᵀ = quatW r * F) :
    (L * F * (Rᵀ)ᴴ)ᵀ = L * F * (Rᵀ)ᴴ := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hr
  have hu : L * F = Rᴴ * (quatW r * F) := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hr.1,Matrix.one_mul]
  rw [hu,transpose_mul,transpose_mul,h,
    show ((Rᵀ)ᴴ)ᵀ = Rᴴ by rfl, show (Rᴴ)ᵀ = (Rᵀ)ᴴ by rfl]
  simp only [Matrix.mul_assoc]

/-- The iY component of L eⱼ R̅ in the convention of (7.5). -/
def ell (L R : Single) (j : Fin 4) : ℝ :=
  ((L * quatW (Pi.single j 1) * (Rᵀ)ᴴ) 0 1).re

set_option maxHeartbeats 1500000 in
theorem ell_linear (L R : Single) (v : Rv) :
    ∑ j, ell L R j * v j = ((L * quatW v * (Rᵀ)ᴴ) 0 1).re := by
  simp [ell,Fin.sum_univ_four,Matrix.mul_apply,Fin.sum_univ_two,
    quatW,quat,spin,Complex.star_def,Pi.single_apply]
  ring

theorem y_of_symmetric {U : Single} (hu : U ∈ SU B) (hs : Uᵀ = U) :
    (U 0 1).re = 0 := by
  obtain ⟨v,_,rfl⟩ := quatW_exists hu
  have h := congrArg (fun W : Single => (W 0 1).re) hs
  simp [quatW,quat,spin,Complex.star_def] at h ⊢
  linarith

theorem lemma71 {L R : Single} {r : Rv} {x y z : S1}
    (hl : L ∈ SU B) (hr : R ∈ SU B) (he : R * L = quatW r) (hc : Cases r x y z) :
    ∃ β v : Rv, unitVec β ∧ unitVec v ∧ (∑ j, ell L R j * v j) = 0 ∧
      (L * quatW v * (Rᵀ)ᴴ)ᵀ = L * quatW v * (Rᵀ)ᴴ ∧
      (let D := central x y z
       let A := quatW β ⊗ₖ quatW v
       D * A * Dᴴ = Aᵀ ∧ Dᴴ * A * D = Aᵀ) := by
  obtain ⟨E,F,hE,hF,hs,hb⟩ := prepare_all hc
  have ha := adjoint_switch hE hF hb
  rw [central_exact] at ha hb
  obtain ⟨β,hβ,rfl⟩ := quatW_exists hE
  obtain ⟨v,hv,rfl⟩ := quatW_exists hF
  have hy := symmetric_lift hr he hs
  refine ⟨β,v,hβ,hv,?_,hy,?_⟩
  · rw [ell_linear]
    exact y_of_symmetric ((SU B).mul_mem ((SU B).mul_mem hl hF) (su_bar hr)) hy
  · have hu := central_un x y z
    dsimp only
    constructor
    · rw [Matrix.mul_assoc,ha,← Matrix.mul_assoc,hu.right,Matrix.one_mul]
    · rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,
        show (central x y z)ᴴ * central x y z = 1 from hu,Matrix.one_mul]

theorem spin_laws :
    (pauliY ⊗ₖ pauliY)ᵀ = pauliY ⊗ₖ pauliY ∧
    (pauliY ⊗ₖ pauliY) * (pauliY ⊗ₖ pauliY) = 1 := by
  have hy : pauliY * pauliY = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliY,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
  constructor
  · ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [pauliY,kroneckerMap_apply]
  · rw [← mul_kronecker_mul,hy,one_kronecker_one]

/-- (7.7), including the second local factor's ordinary symmetry. -/
theorem symmetric_pair {L₁ L₂ R₁ R₂ : Single} {x y z : S1} {r : Rv} {Q₀ Q₁ : Pair}
    (hl₁ : L₁ ∈ SU B) (hl₂ : L₂ ∈ SU B) (hr₁ : R₁ ∈ SU B) (hr₂ : R₂ ∈ SU B)
    (hr : R₂ * L₂ = quatW r) (hc : Cases r x y z)
    (hq : Q₁ = (L₁ ⊗ₖ L₂) * central x y z * (R₁ ⊗ₖ R₂) * Q₀) :
    ∃ F₀ F₁ : Single, F₀ ∈ SU B ∧ F₁ ∈ SU B ∧ F₁ᵀ = F₁ ∧
      (let K := (pauliY ⊗ₖ pauliY) * Q₀ᵀ * (F₀ ⊗ₖ F₁)ᴴ * Q₁
       K = (pauliY ⊗ₖ pauliY) * Kᵀ * (pauliY ⊗ₖ pauliY)) := by
  obtain ⟨β,v,hβ,hv,_,hs,_,hb⟩ := lemma71 hl₂ hr₂ hr hc
  have hl := tensor_su hl₁ hl₂
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hl
  have ht := Cartan.symmetric_pair (central_un x y z) (central_sym x y z)
    hl.1 hb hq spin_laws.1 spin_laws.2
  refine ⟨_,_,(SU B).mul_mem ((SU B).mul_mem hl₁ (quatW_su hβ)) (su_bar hr₁),
    (SU B).mul_mem ((SU B).mul_mem hl₂ (quatW_su hv)) (su_bar hr₂),hs,?_⟩
  dsimp only at ht
  rw [tensor_bar,← mul_kronecker_mul,← mul_kronecker_mul] at ht
  exact ht

end SU8.SymPair
