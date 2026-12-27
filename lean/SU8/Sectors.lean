import SU8.CenterBridge
import SU8.Junction

/-! Four-sector synthesis, §§7.11--7.21. All products are exact matrices. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

variable {n : Type} [Fintype n] [DecidableEq n]

theorem un_of_su {A : Matrix n n ℂ} (h : A ∈ SU n) : Un A := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  exact h.1

theorem su_adj {A : Matrix n n ℂ} (h : A ∈ SU n) : Aᴴ ∈ SU n := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose,
    det_conjTranspose]
  exact ⟨(un_of_su h).adj, by rw [(mem_specialUnitaryGroup_iff.mp h).2,star_one]⟩

theorem su_mul {A B' : Matrix n n ℂ} (h : A ∈ SU n) (k : B' ∈ SU n) :
    A * B' ∈ SU n := (SU n).mul_mem h k

theorem su_frame (q : Full) : frame q ∈ SU B := by
  rw [← packet_eval]
  exact spinGate_su _

theorem su_z (z : Circle) : rotZ z ∈ SU B := by
  rw [← zPacket_eval]
  exact spinGate_su _

theorem spin_form {A : M} (h : A ∈ SU B) :
    A = spin (A 0 0) (A 0 1) := by
  have e : A.adjugate = Aᴴ := by
    rw [← Matrix.one_mul A.adjugate,← show Aᴴ * A = 1 from un_of_su h,
      Matrix.mul_assoc,mul_adjugate,(mem_specialUnitaryGroup_iff.mp h).2,one_smul,Matrix.mul_one]
  rw [adjugate_fin_two] at e
  have p := congrArg (fun X : M => X 0 0) e
  have q := congrArg (fun X : M => X 1 0) e
  simp at p q
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,p,neg_eq_iff_eq_neg.mp q]

theorem frame_of_su {A : M} (h : A ∈ SU B) : ∃ q : Full, frame q = A := by
  have ha := un_of_su h
  rw [spin_form h] at ha
  exact ⟨⟨(A 0 0,A 0 1),by simpa only [Complex.sq_norm] using row_norm ha⟩,(spin_form h).symm⟩

def y (r : Circle) : M := frame (rotY r)

theorem y_su (r : Circle) : y r ∈ SU B := su_frame _

theorem y_real (r : Circle) : (y r)ᵀ = (y r)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y,frame,rotY,spin,Complex.star_def]

theorem square_choice (a b : ℝ) : ∃ z : Circle,
    a * (z.val.re * z.val.re - z.val.im * z.val.im) +
    b * (z.val.re * z.val.im + z.val.im * z.val.re) = 0 := by
  obtain ⟨u,v,hn,he⟩ := Junction.circle_choice a b
  let t : Circle := ⟨⟨u,v⟩,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
    simpa only [pow_two] using hn⟩
  obtain ⟨z,hz⟩ := Rotation.circle_root t
  refine ⟨z,?_⟩
  rw [← Complex.mul_re,← Complex.mul_im,hz]
  exact he

theorem y_turn {A : M} (h : A ∈ SU B) :
    ∃ r : Circle, (((y r)ᴴ * A * y r) 0 1).im = 0 := by
  obtain ⟨r,hr⟩ := square_choice (A 0 1).im (A 0 0).im
  refine ⟨r,?_⟩
  rw [spin_form h]
  simp [y,frame,rotY,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]
  linear_combination hr

theorem sym_of_re {A : M} (h : A ∈ SU B) (e : (A 0 1).re = 0) :
    Aᵀ = A := by
  have q : -conj (A 0 1) = A 0 1 := by
    apply Complex.ext <;> simp [Complex.star_def,e]
  rw [spin_form h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,q]

theorem z_turn {A : M} (h : A ∈ SU B) :
    ∃ z : Circle, ((rotZ z)ᴴ * A * rotZ z)ᵀ = (rotZ z)ᴴ * A * rotZ z := by
  obtain ⟨z,hz⟩ := square_choice (A 0 1).re (A 0 1).im
  refine ⟨z,sym_of_re (su_mul (su_mul (su_adj (su_z z)) h) (su_z z)) ?_⟩
  simp [z_adjoint,rotZ,Reconstruct.flip,pick,mul_diagonal,diagonal_mul,Complex.star_def]
  linear_combination hz
theorem z_sym (v : Circle) : (rotZ v)ᵀ = rotZ v := by simp [rotZ]

theorem y_restore (r : Circle) (A : M) :
    y r * ((y r)ᴴ * A * y r) * (y r)ᴴ = A := by
  have h := (un_of_su (y_su r)).right
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

theorem y_preserves (r : Circle) {A : M} (h : Aᵀ = A) :
    ((y r)ᴴ * A * y r)ᵀ = (y r)ᴴ * A * y r := by
  rw [← y_real,transpose_mul,transpose_mul,h,transpose_transpose,Matrix.mul_assoc]

theorem z_of_zero {A : M} (h : A ∈ SU B) (hz : A 0 1 = 0) :
    ∃ z : Circle, A = rotZ z := by
  have ha := un_of_su h
  rw [spin_form h,hz] at ha
  have hn : ‖A 0 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa using row_norm ha
  refine ⟨⟨A 0 0,hn⟩,?_⟩
  conv => lhs; rw [spin_form h,hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin,rotZ,diagonal_apply,pick]

/-- Real diagonalization on the XZ circle. Works also at ±1. -/
theorem sym_diag {A : M} (h : A ∈ SU B) (hs : Aᵀ = A) :
    ∃ r z : Circle, (y r)ᴴ * A * y r = rotZ z := by
  obtain ⟨r,hr⟩ := y_turn h
  let W := (y r)ᴴ * A * y r
  have hw : W ∈ SU B := su_mul (su_mul (su_adj (y_su r)) h) (y_su r)
  have hw' : Wᵀ = W := y_preserves r hs
  have q : -conj (W 0 1) = W 0 1 := by
    have hq := congrArg (fun X : M => X 0 1) hw'
    change W 1 0 = W 0 1 at hq
    conv at hq => lhs; rw [spin_form hw]
    exact hq
  change (W 0 1).im = 0 at hr
  rw [Complex.conj_eq_iff_im.mpr hr] at q
  exact ⟨r,z_of_zero hw (by linear_combination (-1/2) * q)⟩

theorem z_square (z : Circle) : ∃ u : Circle, rotZ u * rotZ u = rotZ z := by
  obtain ⟨u,hu⟩ := Rotation.circle_root z
  exact ⟨u,by rw [rotZ_mul,show times u u = z from Subtype.ext hu]⟩

/-- Symmetric square root without a principal-root assumption. -/
theorem sym_sqrt {A : M} (h : A ∈ SU B) (hs : Aᵀ = A) :
    ∃ C : M, C ∈ SU B ∧ Cᵀ = C ∧ C * C = A := by
  obtain ⟨r,z,hz⟩ := sym_diag h hs
  obtain ⟨u,hu⟩ := z_square z
  have hr := y_su r
  refine ⟨y r * rotZ u * (y r)ᴴ,su_mul (su_mul hr (su_z u)) (su_adj hr),?_,?_⟩
  · rw [← y_real,transpose_mul,transpose_mul,transpose_transpose,z_sym,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc _ (y r)ᴴ,← Matrix.mul_assoc (y r)ᴴ,← Matrix.mul_assoc (y r)ᴴ,
        show (y r)ᴴ * y r = 1 from un_of_su hr,Matrix.one_mul,← Matrix.mul_assoc,
        Matrix.mul_assoc (y r),hu,← hz,y_restore]

/-- A real upper off-diagonal entry is the sine of the residual Y factor. -/
theorem real_sandwich_y {A : M} (h : A ∈ SU B) (hb : (A 0 1).im = 0) :
    ∃ u e : Circle, A = rotZ u * y e * rotZ u := by
  have ha := un_of_su h
  rw [spin_form h] at ha
  have hb' : ((A 0 1).re : ℂ) = A 0 1 :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hb)
  let e : Circle := ⟨⟨‖A 0 0‖,(A 0 1).re⟩,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hn := row_norm ha
    rw [Complex.sq_norm (A 0 1),Complex.normSq_apply,hb] at hn
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
    change ‖A 0 0‖ * ‖A 0 0‖ + (A 0 1).re * (A 0 1).re = 1
    linarith⟩
  obtain ⟨u,hu⟩ := Rotation.circle_root (argument (A 0 0))
  refine ⟨u,e,(spin_form h).trans (real_sandwich (k := e) ?_ ?_).symm⟩
  · rw [hu]; exact recover_argument _
  · rw [mul_comm u.val,conj_unit,one_mul]; exact hb'

/-- Congruence form needed in (7.12). No division by the XZ norm. -/
theorem y_congruence {A : M} (h : A ∈ SU B) :
    ∃ (C : M) (e : Circle), C ∈ SU B ∧ A = C * y e * Cᵀ := by
  obtain ⟨r,hr⟩ := y_turn h
  obtain ⟨u,e,he⟩ := real_sandwich_y (su_mul (su_mul (su_adj (y_su r)) h) (y_su r)) hr
  refine ⟨y r * rotZ u,e,su_mul (y_su r) (su_z u),?_⟩
  rw [transpose_mul,z_sym,y_real,Matrix.mul_assoc (y r),Matrix.mul_assoc (y r),
    ← Matrix.mul_assoc (rotZ u * y e),← he,← Matrix.mul_assoc,y_restore]

def bar {ι : Type} (A : Matrix ι ι ℂ) := (Aᵀ)ᴴ

omit [DecidableEq n] in
theorem bar_mul (A B' : Matrix n n ℂ) : bar (A*B') = bar A * bar B' := by
  rw [bar,transpose_mul,conjTranspose_mul]; rfl

omit [Fintype n] [DecidableEq n] in
theorem bar_adj (A : Matrix n n ℂ) : bar Aᴴ = Aᵀ := by
  ext i j; simp [bar]

omit [Fintype n] [DecidableEq n] in
theorem bar_entry (A : Matrix n n ℂ) (i j : n) : bar A i j = conj (A i j) := rfl

theorem bar_un {A : Matrix n n ℂ} (h : Un A) : Un (bar A) := by
  rw [Un,bar,conjTranspose_conjTranspose]
  have q := congrArg Matrix.transpose (show Aᴴ * A = 1 from h)
  rw [transpose_mul,transpose_one] at q
  exact q

theorem bar_su {A : Matrix n n ℂ} (h : A ∈ SU n) : bar A ∈ SU n := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  refine ⟨bar_un (un_of_su h),?_⟩
  rw [bar,det_conjTranspose,det_transpose,(mem_specialUnitaryGroup_iff.mp h).2,star_one]

theorem bar_z (z : Circle) : bar (rotZ z) = (rotZ z)ᴴ := by rw [bar,z_sym]

omit [Fintype n] [DecidableEq n] in
theorem bar_invol (A : Matrix n n ℂ) : bar (bar A) = A := by
  ext i j; simp [bar]

theorem bar_y (r : Circle) : bar (y r) = y r := by
  rw [bar,y_real,conjTranspose_conjTranspose]

theorem transpose_tensor (A B' : M) : (A ⊗ₖ B')ᵀ = Aᵀ ⊗ₖ B'ᵀ := by
  ext i j; rfl

theorem remove_congruences {X Y F G L R J : D}
    (he : Y = F * bar X * G) (hf : F = L * J * Lᵀ) (hg : G = Rᵀ * R) :
    Y = L * (J * bar (Lᴴ * X * Rᴴ)) * R := by
  rw [he,hf,hg,bar_mul,bar_mul,bar_adj,bar_adj]
  simp only [Matrix.mul_assoc]

/-- (7.11) implies (7.12), with the two common local factors retained. -/
theorem remove_ends {X Y : D} {F₀ F₁ G₀ G₁ : M}
    (hx : X ∈ SU P) (hf : F₀ ∈ SU B) (hk : F₁ ∈ SU B) (hks : F₁ᵀ = F₁)
    (hg : G₀ ∈ SU B) (hh : G₁ ∈ SU B) (hgs : G₀ᵀ = G₀) (hhs : G₁ᵀ = G₁)
    (he : Y = (F₀ ⊗ₖ F₁) * (Xᵀ)ᴴ * (G₀ ⊗ₖ G₁)) :
    ∃ (A : D) (e : Circle) (L₀ L₁ R₀ R₁ : M), A ∈ SU P ∧
      L₀ ∈ SU B ∧ L₁ ∈ SU B ∧ R₀ ∈ SU B ∧ R₁ ∈ SU B ∧
      X = (L₀ ⊗ₖ L₁) * A * (R₀ ⊗ₖ R₁) ∧
      Y = (L₀ ⊗ₖ L₁) * ((y e ⊗ₖ (1 : M)) * (Aᵀ)ᴴ) * (R₀ ⊗ₖ R₁) := by
  obtain ⟨a,e,ha,hf'⟩ := y_congruence hf
  obtain ⟨b,hb,hb',hk'⟩ := sym_sqrt hk hks
  obtain ⟨c,hc,hc',hg'⟩ := sym_sqrt hg hgs
  obtain ⟨d,hd,hd',hh'⟩ := sym_sqrt hh hhs
  have hl := tensor_su ha hb
  have hr := tensor_su hc hd
  refine ⟨_,e,a,b,c,d,su_mul (su_mul (su_adj hl) hx) (su_adj hr),
    ha,hb,hc,hd,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(un_of_su hl).right,Matrix.one_mul,
      Matrix.mul_assoc,show (c ⊗ₖ d)ᴴ * (c ⊗ₖ d) = 1 from un_of_su hr,Matrix.mul_one]
  · apply remove_congruences he
    · rw [transpose_tensor,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
        hb',hk',hf']
    · rw [transpose_tensor,← mul_kronecker_mul,hc',hd',hg',hh']

theorem y_product (r : Circle) (A B' : M) :
    (y r)ᴴ * (A * B') * y r =
    ((y r)ᴴ * A * y r) * ((y r)ᴴ * B' * y r) := by
  rw [Matrix.mul_assoc _ (y r),← Matrix.mul_assoc (y r),← Matrix.mul_assoc (y r),
    (un_of_su (y_su r)).right,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem z_central {z : Circle} (h : z.val = conj z.val) :
    rotZ z = z.val • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ,pick,diagonal_apply,one_apply,h.symm]

/-- In the central case, obtain the real diagonalizing frame from the other
matrix. Otherwise the commutation identity kills the off-diagonal entry. -/
theorem joint_y {U V : M} (hu : U ∈ SU B) (hv : V ∈ SU B)
    (hs : Uᵀ = U) (ht : Vᵀ = V) (hc : U*V = V*U) :
    ∃ r u v : Circle, (y r)ᴴ * U * y r = rotZ u ∧ (y r)ᴴ * V * y r = rotZ v := by
  obtain ⟨r,u,hru⟩ := sym_diag hu hs
  by_cases he : u.val = conj u.val
  · obtain ⟨s,v,hsv⟩ := sym_diag hv ht
    have hU := (y_restore r U).symm
    rw [hru,z_central he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      (un_of_su (y_su r)).right] at hU
    refine ⟨s,u,v,?_,hsv⟩
    rw [hU,z_central he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      show (y s)ᴴ * y s = 1 from un_of_su (y_su s)]
  let W := (y r)ᴴ * V * y r
  have hW : W ∈ SU B := su_mul (su_mul (su_adj (y_su r)) hv) (y_su r)
  have h' : rotZ u * W = W * rotZ u := by
    rw [← hru]
    unfold W
    rw [← y_product,← y_product,hc]
  have h0 := congrArg (fun Z : M => Z 0 1) h'
  simp [rotZ,mul_diagonal,diagonal_mul,pick] at h0
  have hz : (u.val - conj u.val) * W 0 1 = 0 := by
    rw [sub_mul,h0,mul_comm,sub_self]
  obtain ⟨v,hv'⟩ := z_of_zero hW ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he))
  exact ⟨r,u,v,hru,hv'⟩

theorem bar_cancel {V W : M} (hw : Un W) (hr : (Vᴴ * W)ᵀ = Vᴴ * W) :
    bar W * (Vᴴ * W) = bar V := by
  rw [← hr,transpose_mul,← Matrix.mul_assoc,show bar W * Wᵀ = 1 by simpa only [bar,conjTranspose_conjTranspose] using (bar_un hw).right,
    Matrix.one_mul]; rfl

/-- The last sector follows from symmetry of Vᴴ W. -/
theorem last_sector {V W : M} (hw : Un W) (hr : (Vᴴ * W)ᵀ = Vᴴ * W)
    (t : Circle) :
    (bar W * rotZ t) * ((V * rotZ t)ᴴ * (W * (rotZ t)ᴴ)) = bar (V * rotZ t) := by
  rw [conjTranspose_mul,bar_mul,bar_z,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (bar W),← Matrix.mul_assoc (rotZ t),(z_unit t).right,Matrix.one_mul,
    Matrix.mul_assoc _ Vᴴ,bar_cancel hw hr]

theorem z_sandwich_sym {U : M} (hs : Uᵀ = U) (t : Circle) :
    ((rotZ t)ᴴ * U * (rotZ t)ᴴ)ᵀ = (rotZ t)ᴴ * U * (rotZ t)ᴴ := by
  rw [z_adjoint,transpose_mul,transpose_mul,z_sym,hs,Matrix.mul_assoc]

theorem sym_reciprocal (A : M) : (Aᴴ * bar A)ᵀ = Aᴴ * bar A := by
  change (Aᴴ * Aᴴᵀ)ᵀ = Aᴴ * Aᴴᵀ
  rw [transpose_mul,transpose_transpose]

/-- The two relatives commute for a structural reason. Their product is
Aᴴ conj(A), which is symmetric. This bypasses the entire cross-product
calculation (7.19)--(7.21) and has no exceptional-axis cases. -/
theorem relative_commute {A B' C : M}
    (hu : (Aᴴ * B')ᵀ = Aᴴ * B') (hv : (Aᴴ * C)ᵀ = Aᴴ * C)
    (hl : C * (Aᴴ * B') = bar A) :
    (Aᴴ * B') * (Aᴴ * C) = (Aᴴ * C) * (Aᴴ * B') := by
  have e : (Aᴴ * C) * (Aᴴ * B') = Aᴴ * bar A := by rw [Matrix.mul_assoc Aᴴ C,hl]
  have q := congrArg Matrix.transpose e
  rw [transpose_mul,hu,hv,sym_reciprocal,← e] at q
  exact q

theorem common_circle {A B' C : M} (ha : A ∈ SU B) (hb : B' ∈ SU B) (hc : C ∈ SU B)
    (hu : (Aᴴ * B')ᵀ = Aᴴ * B') (hv : (Aᴴ * C)ᵀ = Aᴴ * C)
    (hl : C * (Aᴴ * B') = bar A) :
    ∃ r u v : Circle, B' * y r = A * y r * rotZ u ∧ C * y r = A * y r * rotZ v ∧
      bar A * y r = A * y r * rotZ v * rotZ u := by
  obtain ⟨r,u,v,he,hf⟩ := joint_y (su_mul (su_adj ha) hb) (su_mul (su_adj ha) hc) hu hv
    (relative_commute hu hv hl)
  have clear (X Y : M) (z : Circle) (h : (y r)ᴴ * X * y r = rotZ z) :
      Y * X * y r = Y * y r * rotZ z := by
    rw [← h,Matrix.mul_assoc Y (y r),← Matrix.mul_assoc (y r),← Matrix.mul_assoc (y r),
      (un_of_su (y_su r)).right,Matrix.one_mul,Matrix.mul_assoc]
  have f := clear _ A v hf
  have g := clear _ A u he
  rw [← Matrix.mul_assoc A Aᴴ,(un_of_su ha).right,Matrix.one_mul] at f g
  exact ⟨r,u,v,g,f,by rw [← hl,clear _ C u he,f]⟩

theorem z_comm (u v : Circle) : rotZ u * rotZ v = rotZ v * rotZ u := by
  rw [rotZ_mul,rotZ_mul,show times u v = times v u from Subtype.ext (mul_comm _ _)]

theorem z_adj_comm (u v : Circle) : rotZ u * (rotZ v)ᴴ = (rotZ v)ᴴ * rotZ u := by
  rw [z_adjoint,z_comm]

theorem outer_pair (T : M) (u v : Circle) :
    ∃ F : M, F = T * rotZ v * rotZ u ∧
      F * (rotZ v)ᴴ * (rotZ u)ᴴ = T ∧
      F * (rotZ v)ᴴ * rotZ u = T * (rotZ u * rotZ u) ∧
      F * rotZ v * (rotZ u)ᴴ = T * (rotZ v * rotZ v) ∧
      F * rotZ v * rotZ u = T * (rotZ v * rotZ v) * (rotZ u * rotZ u) := by
  have a : T * rotZ v * rotZ u * (rotZ v)ᴴ = T * rotZ u := by
    rw [Matrix.mul_assoc _ (rotZ u),z_adj_comm,← Matrix.mul_assoc,Matrix.mul_assoc T (rotZ v),
      (z_unit v).right,Matrix.mul_one]
  have b : T * rotZ v * rotZ u * rotZ v = T * (rotZ v * rotZ v) * rotZ u := by
    rw [Matrix.mul_assoc _ (rotZ u),z_comm u v,← Matrix.mul_assoc,Matrix.mul_assoc T (rotZ v)]
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · rw [a,Matrix.mul_assoc,(z_unit u).right,Matrix.mul_one]
  · rw [a,Matrix.mul_assoc]
  · rw [b,Matrix.mul_assoc _ (rotZ u),(z_unit u).right,Matrix.mul_one]
  · rw [b,Matrix.mul_assoc _ (rotZ u)]

/-- (7.20)--(7.21) realized by exact SU(2) matrices. The two input sectors
are arbitrary. The last two are their conjugates in reversed order.
The rightmost common frame is real, as required on wire three. -/
theorem four_sectors {A B' : M} (ha : A ∈ SU B) (hb : B' ∈ SU B) :
    ∃ (β t r u v : Circle) (F : M), F ∈ SU B ∧
      A * rotZ β * rotZ t * y r = F * (rotZ v)ᴴ * (rotZ u)ᴴ ∧
      B' * rotZ β * (rotZ t)ᴴ * y r = F * (rotZ v)ᴴ * rotZ u ∧
      bar B' * (rotZ β)ᴴ * rotZ t * y r = F * rotZ v * (rotZ u)ᴴ ∧
      bar A * (rotZ β)ᴴ * (rotZ t)ᴴ * y r = F * rotZ v * rotZ u := by
  obtain ⟨β,hβ⟩ := z_turn (su_mul (su_adj ha) hb)
  let V := A * rotZ β
  let W := B' * rotZ β
  have hv : V ∈ SU B := su_mul ha (su_z β)
  have hw : W ∈ SU B := su_mul hb (su_z β)
  have hr : (Vᴴ * W)ᵀ = Vᴴ * W := by
    simpa only [V,W,conjTranspose_mul,Matrix.mul_assoc] using hβ
  obtain ⟨t,ht⟩ := z_turn (su_mul (su_adj hv) (bar_su hw))
  have hs : ((V * rotZ t)ᴴ * (W * (rotZ t)ᴴ))ᵀ =
      (V * rotZ t)ᴴ * (W * (rotZ t)ᴴ) := by
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using z_sandwich_sym hr t
  have ht' : ((V * rotZ t)ᴴ * (bar W * rotZ t))ᵀ =
      (V * rotZ t)ᴴ * (bar W * rotZ t) := by
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using ht
  have hq := su_mul hv (su_z t)
  obtain ⟨r,x,z,hrb,hrc,hrd⟩ := common_circle hq (su_mul hw (su_adj (su_z t)))
    (su_mul (bar_su hw) (su_z t)) hs ht' (last_sector (un_of_su hw) hr t)
  obtain ⟨u,hu⟩ := z_square x
  obtain ⟨v,hv'⟩ := z_square z
  obtain ⟨F,hF,h₀,h₁,h₂,h₃⟩ := outer_pair (V * rotZ t * y r) u v
  refine ⟨β,t,r,u,v,F,?_,h₀.symm,?_,?_,?_⟩
  · rw [hF]; exact su_mul (su_mul (su_mul hq (y_su r)) (su_z v)) (su_z u)
  · rw [h₁,hu]; exact hrb
  · rw [h₂,hv']
    simpa only [W,bar_mul,bar_z] using hrc
  · rw [h₃,hu,hv']
    simpa only [V,bar_mul,bar_z] using hrd

end SU8.Sectors
