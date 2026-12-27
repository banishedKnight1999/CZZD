import SU8.RightLayers
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

theorem spin_form {U : Single} (hu : U ∈ SU B) : U = spin (U 0 0) (U 0 1) := by
  obtain ⟨r,_,rfl⟩ := quatW_exists hu
  rfl

theorem axis_diag {U : Single} (hu : U ∈ SU B) :
    ∃ (V : Single) (z : Circle), V ∈ SU B ∧ cov V U = rotZ z := by
  have h : (Complex.I • (U - Uᴴ))ᴴ = Complex.I • (U - Uᴴ) := by
    rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  obtain ⟨V,hv,e,he⟩ := herm_diag h
  have ho : Complex.I • (cov V U - (cov V U)ᴴ) = diagonal e := by
    rw [← he,cov,cov,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc Vᴴ Uᴴ]
  have hs := su_cov hv hu
  have hc := spin_form hs
  generalize hw : cov V U = W at hs hc ho ⊢
  have h0 := congrArg (fun M : Single => M 0 1) ho
  rw [hc] at h0
  simp [spin] at h0
  have hy : W 0 1 = 0 := h0
  rw [hy] at hc
  have hz := row_norm (hc ▸ (uu hs) : Un (spin (W 0 0) 0))
  have hn : ‖W 0 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [Complex.sq_norm] using hz
  refine ⟨V,⟨W 0 0,hn⟩,hv,?_⟩
  rw [hw];apply hc.trans;ext i j;fin_cases i <;> fin_cases j <;> simp [spin,rotZ,pick]

theorem tr2 (X : Single) : X.trace = X 0 0 + X 1 1 := by
  simp [Matrix.trace,Fin.sum_univ_two]

theorem diag_re {X : Single} (hx : Xᴴ = X) (i : B) : (X i i).im = 0 := by
  have e := congrArg (fun U : Single => (U i i).im) hx
  simp [Complex.star_def] at e
  linarith

theorem hdiag_zero {X : Single} (hx : Xᴴ = X) (ht : X.trace = 0) :
    ∃ V : Single, V ∈ SU B ∧ cov V X 0 0 = 0 := by
  obtain ⟨V,hv,e,he⟩ := herm_diag hx
  have hq := cov_trace (uu hv) X
  rw [he,ht,tr2,diagonal_apply_eq,diagonal_apply_eq] at hq
  have hc : frame (rotY quarter) ∈ SU B := by
    rw [← packet_eval]; exact spinGate_su _
  refine ⟨V*frame (rotY quarter),(SU B).mul_mem hv hc,?_⟩
  rw [cov_cov,he,cov]
  simp only [Matrix.mul_apply,Fin.sum_univ_two, diagonal_apply] 
  rw [eq_neg_of_add_eq_zero_left hq]
  simp [Matrix.mul_apply,Fin.sum_univ_two,quarter,frame,rotY,spin,
    Complex.star_def]

theorem proj_zero {r X : Single} (hr : r ∈ SU B) (hx : Xᴴ = X)
    (ht : X.trace = 0) (hm : (r*X).trace.im = 0) :
    ∃ (V : Single) (z : Circle), V ∈ SU B ∧ cov V r = rotZ z ∧ cov V X 0 0 = 0 := by
  obtain ⟨V,z,hv,hz⟩ := axis_diag hr
  by_cases h : z.val.im = 0
  · obtain ⟨W,hw,he⟩ := hdiag_zero hx ht
    refine ⟨W,z,hw,?_,he⟩
    have hd : rotZ z = z.val • (1:Single) := by
      have hc : conj z.val = z.val := by apply Complex.ext <;> simp [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pick,rotZ,Matrix.one_apply,Complex.star_def,hc]
    rw [← uncov (uu hv) r,hz,hd,cov,cov,conjTranspose_conjTranspose,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,(uu hv).right,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,show Wᴴ*W=1 from uu hw]
  · refine ⟨V,z,hv,hz,?_⟩
    rw [← cov_trace (uu hv),cov_mul (uu hv),hz,tr2] at hm
    rw [← cov_trace (uu hv),tr2] at ht
    simp only [rotZ,diagonal_mul] at hm
    rw [eq_neg_of_add_eq_zero_right ht] at hm
    have hd := diag_re (cov_h (V:=V) hx) 0
    simp [diagonal_mul,rotZ,pick,Complex.star_def,hd] at hm
    apply Complex.ext
    · exact hm.resolve_left h
    · exact hd


theorem herm10 {X : Single} (hx : Xᴴ = X) : X 1 0 = conj (X 0 1) :=
  (congrArg (fun W : Single => W 1 0) hx).symm

theorem phase_choice {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    ∃ d : Circle, d.val * d.val * d.val * d.val * x = y := by
  obtain ⟨z,hz⟩ := Rotation.circle_root (times (argument y) (flip (argument x)))
  obtain ⟨d,hd⟩ := Rotation.circle_root z
  refine ⟨d,?_⟩
  change z.val * z.val = (argument y).val * conj (argument x).val at hz
  have e : conj (argument x).val * x = ↑‖x‖ := by
    calc
      _ = conj (argument x).val * ((argument x).val * ↑‖x‖) := by rw [recover_argument]
      _ = _ := by rw [← mul_assoc,conj_unit,one_mul]
  rw [mul_assoc (d.val * d.val),hd,hz,mul_assoc,e,h,recover_argument]

theorem phase_align {X Y : Single} (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (ht : X.trace = Y.trace) (hd : X.det = Y.det) (hz : X 0 0 = Y 0 0) :
    ∃ d : Circle, cov (rotZ d)ᴴ X = cov (rotZ d) Y := by
  rw [tr2,tr2,hz] at ht
  have h1 := add_left_cancel ht
  rw [det_fin_two,det_fin_two,hz,h1,herm10 hx,herm10 hy] at hd
  have he := sub_right_inj.mp hd
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.sq_norm,← Complex.sq_norm] at he
  obtain ⟨d,hd⟩ := phase_choice ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (Complex.ofReal_injective he))
  refine ⟨d,?_⟩
  have h2 : cov (rotZ d)ᴴ X 0 1 = cov (rotZ d) Y 0 1 := by
    simp [cov,rotZ,pick,Complex.star_def,diagonal_mul,mul_diagonal]
    rw [← hd]
    calc
      _ = d.val * d.val * X 0 1 * ((conj d.val * d.val) * (conj d.val * d.val)) := by
        rw [conj_unit];ring
      _ = _ := by ring
  have he0 (i : B) (h : X i i = Y i i) : cov (rotZ d)ᴴ X i i = cov (rotZ d) Y i i := by
    simp [cov,rotZ,diagonal_mul,mul_diagonal,h]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact he0 0 hz
  · exact h2
  · exact (herm10 (cov_h hx)).trans (by rw [h2,← herm10 (cov_h hy)];rfl)
  · exact he0 1 h1

end SU8.RightLayers
