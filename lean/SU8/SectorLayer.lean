import SU8.Sectors

/-! Matrix synthesis of the outer three-edge layer in §7.18. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

def TripleLeft (A B' : D) : Prop :=
  ∃ (F U V W X₀ X₁ : M) (u v w a b c d h k f : Circle),
    F ∈ SU B ∧ U ∈ SU B ∧ V ∈ SU B ∧ W ∈ SU B ∧ X₀ ∈ SU B ∧ X₁ ∈ SU B ∧
    ctrl A B' = tensor (rotZ u) F U * slab w v a * tensor 1 V (y h) *
      slab oneC b c * tensor 1 W (y k) * slab quarter d f * tensor 1 X₀ X₁

def blk (a b : M) : D := pzero ⊗ₖ a + pone ⊗ₖ b

theorem blk_mul (a b c d : M) :
    blk a b * blk c d = blk (a*c) (b*d) := by
  have h00 : pzero * pzero = pzero := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,Matrix.mul_apply,Fin.sum_univ_two]
  have h01 : pzero * pone = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h10 : pone * pzero = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h11 : pone * pone = pone := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pone,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [blk,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    h00,h01,h10,h11,zero_kronecker,zero_add,add_zero]


theorem blk_z (v : Circle) (F : M) :
    rotZ v ⊗ₖ F = blk (v.val • F) (conj v.val • F) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> simp [rotZ,pick,diagonal_apply,blk,pzero,pone]

theorem ctrl_z (v : Circle) (X : D) :
    rotZ v ⊗ₖ X = ctrl (v.val • X) (conj v.val • X) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> simp [rotZ,pick,diagonal_apply,ctrl,pzero,pone]

theorem blk_back (F : M) : (1:M) ⊗ₖ F = blk F F := by
  have h : pzero + pone = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.one_apply]
  rw [blk,← add_kronecker,h]

theorem blk_scale (c : ℂ) (A B' : M) :
    c • blk A B' = blk (c • A) (c • B') := by
  ext i j
  simp [blk,mul_add,mul_left_comm]

theorem blk_zz (z : Circle) : zz2 z = blk (rotZ z) ((rotZ z)ᴴ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [zz2,blk,rotZ,pick,pzero,pone,diagonal_apply] <;>
      intro eq <;> exact False.elim (by revert eq; decide)

theorem blk_adj (A B' : M) : (blk A B')ᴴ = blk Aᴴ B'ᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> simp [blk,pzero,pone]

theorem blk_bar (A B' : M) : bar (blk A B') = blk (bar A) (bar B') := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> simp [blk,pzero,pone,bar]

theorem blk_unit {A B' : M} (h : Un (blk A B')) : Un A ∧ Un B' := by
  rw [Un,blk_adj,blk_mul] at h
  constructor
  · ext i j
    simpa [blk,pzero,pone,one_apply] using congrArg (fun T : D => T (0,i) (0,j)) h
  · ext i j
    simpa [blk,pzero,pone,one_apply] using congrArg (fun T : D => T (1,i) (1,j)) h

theorem unit_phase {T : M} (h : Un T) :
    ∃ (a : Circle) (A : M), A ∈ SU B ∧ T = a.val • A := by
  have hn : ‖T.det‖ = 1 := by
    have hh := congrArg det (show Tᴴ * T = 1 from h)
    rw [det_mul,det_conjTranspose,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm,det_one] at hh
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa using (Complex.ofReal_injective (hh.trans Complex.ofReal_one.symm))
  obtain ⟨a,ha⟩ := Rotation.circle_root ⟨T.det,hn⟩
  change a.val * a.val = T.det at ha
  have hc : a.val * conj a.val = 1 := by rw [mul_comm,conj_unit]
  refine ⟨a,conj a.val • T,?_,by rw [smul_smul,hc,one_smul]⟩
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose,
    conjTranspose_smul,Complex.star_def,starRingEnd_self_apply,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hc,one_smul,det_smul,← ha]
  refine ⟨h,?_⟩
  rw [show Fintype.card B = 2 from Fintype.card_fin _,← pow_two,← mul_pow,conj_unit,one_pow]

theorem four_phases (a b e : Circle) :
    ∃ u v w : Circle,
      u.val * v.val * w.val = a.val ∧
      u.val * conj v.val * conj w.val = b.val ∧
      conj u.val * v.val * conj w.val = Complex.I * e.val * conj b.val ∧
      conj u.val * conj v.val * w.val = -Complex.I * conj e.val * conj a.val := by
  obtain ⟨u,hu⟩ := Rotation.circle_root (times a b)
  change u.val * u.val = a.val * b.val at hu
  obtain ⟨v,w,hv,hw⟩ := two_phases (times (Reconstruct.flip u) a)
    (times u (times (times imaginary e) (Reconstruct.flip b)))
  change v.val*w.val = conj u.val * a.val at hv
  change v.val*conj w.val = u.val * (Complex.I * e.val * conj b.val) at hw
  have hv' := congrArg (starRingEnd ℂ) hv
  have hw' := congrArg (starRingEnd ℂ) hw
  have hu' := congrArg (starRingEnd ℂ) hu
  simp only [map_mul,starRingEnd_self_apply,Complex.conj_I] at hv' hw' hu'
  refine ⟨u,v,w,?_,?_,?_,?_⟩
  · rw [mul_assoc,hv,← mul_assoc,mul_comm u.val,conj_unit,one_mul]
  · rw [mul_assoc,hv',← mul_assoc,hu,mul_comm a.val,mul_assoc,mul_comm a.val,conj_unit,mul_one]
  · rw [mul_assoc,hw,← mul_assoc,conj_unit,one_mul]
  · rw [mul_assoc,hw',← mul_assoc,hu']
    linear_combination (-Complex.I * conj e.val * conj a.val) * conj_unit b

def quad (T U : M) (e : Circle) : Gate :=
  ctrl (blk T U) (blk ((Complex.I * e.val) • bar U) ((-Complex.I * conj e.val) • bar T))

theorem dual0 (z : Circle) : dual oneC z =
    ctrl ((1:M) ⊗ₖ rotZ z) ((1:M) ⊗ₖ (rotZ z)ᴴ) := by
  rw [dual,← z_adjoint,← z_adjoint,rotZ_one,conjTranspose_one]

theorem slab_pair (w v a : Circle) :
    slab w (Reconstruct.flip v) (Reconstruct.flip a) =
      ctrl (blk (w.val • ((rotZ v)ᴴ * (rotZ a)ᴴ))
        (conj w.val • ((rotZ v)ᴴ * rotZ a)))
        (blk (conj w.val • (rotZ v * (rotZ a)ᴴ))
          (w.val • (rotZ v * rotZ a))) := by
  rw [slab,spectator_comm,dual,back_ctrl,ctrl_mul]
  simp only [blk_zz,blk_z,blk_mul,← z_adjoint,conjTranspose_conjTranspose,
    Matrix.smul_mul]
  rw [z_adjoint w,blk_z,blk_mul,Matrix.smul_mul,Matrix.smul_mul]
  simp only [Reconstruct.flip,starRingEnd_self_apply]

theorem outer_quad (u v w a b : Circle) (F : M) :
    tensor (rotZ u) (rotZ v) F * slab w (Reconstruct.flip a) (Reconstruct.flip b) =
    ctrl (blk ((u.val*v.val*w.val) • (F * (rotZ a)ᴴ * (rotZ b)ᴴ))
       ((u.val*conj v.val*conj w.val) • (F * (rotZ a)ᴴ * rotZ b)))
      (blk ((conj u.val*v.val*conj w.val) • (F * rotZ a * (rotZ b)ᴴ))
       ((conj u.val*conj v.val*w.val) • (F * rotZ a * rotZ b))) := by
  simp only [tensor,ctrl_z,blk_z,blk_scale,slab_pair,ctrl_mul,blk_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_assoc,mul_comm (_ : ℂ),mul_left_comm (_ : ℂ)]

theorem bar_scale (c : ℂ) (A : M) : bar (c • A) = conj c • bar A := by
  ext i j; simp [bar,mul_comm]

/-- The entire four-sector layer, including the four scalar phases. -/
theorem quad_layer {T U : M} (hT : Un T) (hU : Un U) (e : Circle) :
    ∃ (u v w a b β t r : Circle) (F : M), F ∈ SU B ∧
      quad T U e * dual oneC β * back (zz2 t) * tensor 1 1 (y r) =
        tensor (rotZ u) (rotZ v) F * slab w a b := by
  obtain ⟨x,A,ha,hx⟩ := unit_phase hT
  obtain ⟨z,B',hb,hz⟩ := unit_phase hU
  obtain ⟨u,v,w,h₀,h₁,h₂,h₃⟩ := four_phases x z e
  obtain ⟨β,t,r,b,a,F,hF,hr₀,hr₁,hr₂,hr₃⟩ := four_sectors ha hb
  refine ⟨u,v,w,Reconstruct.flip a,Reconstruct.flip b,β,t,r,F,hF,?_⟩
  rw [outer_quad,h₀,h₁,h₂,h₃,← hr₀,← hr₁,← hr₂,← hr₃,
    hx,hz,quad,bar_scale,bar_scale,dual0,show tensor 1 1 (y r) = back ((1:M) ⊗ₖ y r) from rfl]
  simp only [back_ctrl,blk_back,blk_zz,ctrl_mul,blk_mul,Matrix.smul_mul,smul_smul]

def fx : M := spin (Real.sqrt 2 / 2 : ℝ) (((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
def sy (k : Circle) : D := (fx ⊗ₖ (1:M)) * zz2 k * (fxᴴ ⊗ₖ (1:M))
def transform (H : M) (m o r n k : Circle) : D :=
  (fx ⊗ₖ y m) * zz2 o * (H ⊗ₖ (rotZ r * y n)) * sy k

end SU8.Sectors
