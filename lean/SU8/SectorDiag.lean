import SU8.SectorLayer

/-! Simultaneous two by two diagonalization in the restricted spectator basis. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

theorem phase_align {a b : ℂ} (h : ‖a‖ = ‖b‖) :
    ∃ z : Circle, conj z.val * a * conj z.val = z.val * b * z.val := by
  obtain ⟨u,v,hu,hv⟩ := two_phases (argument a) (argument b)
  obtain ⟨z,hz⟩ := Rotation.circle_root v
  have ha := recover_argument a
  have hb := recover_argument b
  rw [h,← hu,← hz] at ha
  rw [← hv,← hz,map_mul] at hb
  refine ⟨z,?_⟩
  calc
    _ = conj z.val * (u.val * (z.val * z.val) * (‖b‖:ℂ)) * conj z.val := by rw [ha]
    _ = z.val * (u.val * (conj z.val * conj z.val) * (‖b‖:ℂ)) * z.val := by ring
    _ = _ := by rw [hb]

theorem norm_of_cross {a b : ℂ} (h : a * conj a = b * conj b) : ‖a‖ = ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,mul_comm (conj a),
    mul_comm (conj b),h]

theorem align_normal {A : M} (h : A * Aᴴ = Aᴴ * A) :
    ∃ z : Circle, ((rotZ z)ᴴ * A * rotZ z)ᵀ = (rotZ z)ᴴ * A * rotZ z := by
  have q := congrArg (fun T : M => T 0 0) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def] at q
  have hn : ‖A 0 1‖ = ‖A 1 0‖ := by
    apply norm_of_cross
    linear_combination q
  obtain ⟨z,hz⟩ := phase_align hn
  refine ⟨z,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z_adjoint,rotZ,Reconstruct.flip,pick,mul_diagonal,diagonal_mul,Complex.star_def,hz]

theorem aligned_choice (a b : ℂ) (h : a * conj b = b * conj a) :
    ∃ r : Circle, a * (r.val.re * r.val.re - r.val.im * r.val.im : ℝ) +
      b * (r.val.re * r.val.im + r.val.im * r.val.re : ℝ) = 0 := by
  have he := congrArg Complex.im h
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at he
  have e : a.re * b.im = a.im * b.re := by linarith
  by_cases haz : a.re = 0 ∧ b.re = 0
  · obtain ⟨r,hr⟩ := square_choice a.im b.im
    refine ⟨r,?_⟩
    apply Complex.ext <;> simp [haz.1,haz.2,hr]
  obtain ⟨r,hr⟩ := square_choice a.re b.re
  refine ⟨r,?_⟩
  apply Complex.ext
  · simp [hr]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,Complex.zero_im]
  by_cases ha : a.re = 0
  · apply mul_left_cancel₀ (show b.re ≠ 0 from fun hb => haz ⟨ha,hb⟩)
    linear_combination b.im * hr - (r.val.re * r.val.re - r.val.im * r.val.im) * e
  · apply mul_left_cancel₀ ha
    linear_combination a.im * hr + (r.val.re * r.val.im + r.val.im * r.val.re) * e

def clean (A : M) := A 0 1 = 0 ∧ A 1 0 = 0

theorem symmetric_normal {A : M} (hn : A * Aᴴ = Aᴴ * A) (hs : Aᵀ = A) :
    ∃ r : Circle, clean ((y r)ᴴ * A * y r) := by
  have h := congrArg (fun T : M => T 0 1) hn
  have h' : A 1 0 = A 0 1 := congrArg (fun T : M => T 0 1) hs
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,h'] at h
  let a := 2*A 0 1
  let b := A 0 0-A 1 1
  have e : a * conj b = b * conj a := by
    simp only [a,b,map_sub,map_mul,map_ofNat]
    linear_combination -2*h
  obtain ⟨r,hr⟩ := aligned_choice a b e
  have hz : ((y r)ᴴ * A * y r) 0 1 = 0 := by
    simp [y,frame,rotY,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,h']
    simp only [a,b,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul] at hr
    linear_combination (1/2) * hr
  exact ⟨r,hz,(congrArg (fun T : M => T 0 1) (y_preserves r hs)).trans hz⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem conj_product {R : Matrix ι ι ℂ} (hr : Un R) (A C : Matrix ι ι ℂ) :
    (Rᴴ * A * R) * (Rᴴ * C * R) = Rᴴ * (A * C) * R := by
  rw [Matrix.mul_assoc _ R,← Matrix.mul_assoc R,← Matrix.mul_assoc R,hr.right,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem conj_normal {A R : M} (hr : Un R) (h : A * Aᴴ = Aᴴ * A) :
    (Rᴴ * A * R) * (Rᴴ * A * R)ᴴ = (Rᴴ * A * R)ᴴ * (Rᴴ * A * R) := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc Rᴴ Aᴴ,conj_product hr,conj_product hr,h]

theorem normal_diag {A : M} (h : A * Aᴴ = Aᴴ * A) :
    ∃ r n : Circle, clean ((basis r n)ᴴ * A * basis r n) := by
  obtain ⟨r,hr⟩ := align_normal h
  obtain ⟨n,hn⟩ := symmetric_normal (conj_normal (z_unit r) h) hr
  exact ⟨r,n,by simpa only [basis,conjTranspose_mul,y,Matrix.mul_assoc] using hn⟩

theorem clean_comm {A C : M} (h : A * C = C * A) (ha : clean A)
    (he : A 0 0 ≠ A 1 1) : clean C := by
  have e := congrArg (fun T : M => T 0 1) h
  have f := congrArg (fun T : M => T 1 0) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,ha.1,ha.2] at e f
  constructor <;> apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  · linear_combination e
  · linear_combination -f

theorem joint_normal {A C : M} (ha : Aᴴ = A) (hc : C * Cᴴ = Cᴴ * C)
    (he : A * C = C * A) :
    ∃ r n : Circle, clean ((basis r n)ᴴ * A * basis r n) ∧
      clean ((basis r n)ᴴ * C * basis r n) := by
  obtain ⟨r,n,h⟩ := normal_diag (A := A) (by rw [ha])
  let R := basis r n
  have hr : Un R := basis_unit _ _
  let X := Rᴴ * A * R
  change clean X at h
  by_cases hd : X 0 0 = X 1 1
  · have hx : X = X 1 1 • (1:M) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd,h.1,h.2,one_apply]
    have eq : R * X * Rᴴ = A := by
      dsimp [X]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hr.right,Matrix.one_mul,Matrix.mul_assoc,hr.right,
        Matrix.mul_one]
    rw [hx,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hr.right] at eq
    obtain ⟨s,m,hm⟩ := normal_diag hc
    refine ⟨s,m,?_,hm⟩
    rw [← eq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show (basis s m)ᴴ * basis s m = 1 from basis_unit _ _]
    simp [clean,one_apply]
  refine ⟨r,n,h,clean_comm ?_ h hd⟩
  change (Rᴴ * A * R) * (Rᴴ * C * R) = (Rᴴ * C * R) * (Rᴴ * A * R)
  rw [conj_product hr,conj_product hr,he]

end SU8.Sectors
