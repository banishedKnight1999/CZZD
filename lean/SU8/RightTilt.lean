import SU8.RightPlane

/-! The final free Z phase in (9.9)–(9.10).
Choose the pre-conjugation axis by imposing one real trace equation on
Qᴴ R_Z(t)². This retains the central branch without dividing by a sine. -/
noncomputable section
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.RightLayers SU8.RightPlane
open scoped Kronecker ComplexConjugate
namespace SU8.RightTilt

/-- Pauli coordinates with no implicit normalization. -/
def sigma (x y z : ℝ) : Single :=
  !![(z:ℂ),(x:ℂ)-(y:ℂ)*Complex.I;(x:ℂ)+(y:ℂ)*Complex.I,-(z:ℂ)]

def turn (c s : ℝ) (b : Single) : Single :=
  (c:ℂ) • (1:Single) + ((s:ℂ)*Complex.I) • b

theorem sigma_vec (x y z : ℝ) : Vec (sigma x y z) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma,Complex.star_def]; ring
  · simp [trace,Fin.sum_univ_two,sigma]

theorem sigma_det (x y z : ℝ) : (sigma x y z).det = -((x^2+y^2+z^2 : ℝ):ℂ) := by
  simp [det_fin_two,sigma]
  linear_combination (y:ℂ)^2 * Complex.I_sq

theorem sigma_axis {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) : Axis (sigma x y z) :=
  ⟨sigma_vec x y z,by rw [sigma_det,h,Complex.ofReal_one]⟩

theorem hom (s x y z : ℝ) :
    sigma (s*x) (s*y) (s*z) = (s:ℂ) • sigma x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma] <;> ring

theorem quat_turn (a x y z : ℝ) :
    quat a x y z = turn a 1 (sigma x y z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [turn,quat,spin,sigma,Complex.star_def,Matrix.one_apply]

theorem trace_real {r b : Single} (hr : Vec r) (hb : Vec b) :
    (trace (r * b)).im = 0 := by
  have h := trace_conjTranspose (r * b)
  rw [conjTranspose_mul,hr.1,hb.1,trace_mul_comm,Complex.star_def] at h
  have e := congrArg Complex.im h
  rw [Complex.conj_im] at e
  linarith

theorem fallback {r : Single} (hr : Vec r) :
    ∃ b : Single, Axis b ∧ trace (r * b) = 0 := by
  obtain ⟨x,y,hu,he⟩ := Junction.circle_choice (trace (r * pauliX)).re
    (trace (r * pauliY)).re
  have ha : Axis (sigma x y 0) := sigma_axis (by simpa using hu)
  refine ⟨sigma x y 0,ha,Complex.ext ?_ (trace_real hr ha.1)⟩
  have h : sigma x y 0 = (x:ℂ) • pauliX + (y:ℂ) • pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma,pauliX,pauliY]; ring
  rw [h,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul]
  simpa [mul_comm] using he

/-- Axis-angle recovery under the trace constraint. -/
theorem split {r X : Single} (hr : Vec r) (hx : X ∈ SU B) (hp : (trace (r * X)).im = 0) :
    ∃ (b : Single) (c s : ℝ), Axis b ∧ trace (r * b) = 0 ∧
      c^2+s^2=1 ∧ X = turn c s b := by
  obtain ⟨q,hq,e⟩ := quatW_exists hx
  have hu : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    simpa only [unitVec,Fin.sum_univ_four,pow_two] using hq
  rw [e,quatW,quat_turn] at hp ⊢
  let t := q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  by_cases hz : t = 0
  · obtain ⟨b,hb,he⟩ := fallback hr
    unfold t at hz
    have h1 : q 1 = 0 := by nlinarith [sq_nonneg (q 2),sq_nonneg (q 3)]
    have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1),sq_nonneg (q 3)]
    have h3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1),sq_nonneg (q 2)]
    have h0 : sigma 0 0 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sigma]
    exact ⟨b,q 0,0,hb,he,by linarith,by simp [h1,h2,h3,h0,turn]⟩
  let s := Real.sqrt t
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm hz))).ne'
  have hsq : s^2 = t := Real.sq_sqrt ht
  let b := sigma (q 1/s) (q 2/s) (q 3/s)
  have hb : Axis b := by
    apply sigma_axis
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,hsq]
    exact div_self hz
  have hv : sigma (q 1) (q 2) (q 3) = (s:ℂ) • b := by
    unfold b
    rw [← hom,mul_div_cancel₀ _ hs,mul_div_cancel₀ _ hs,mul_div_cancel₀ _ hs]
  have he : turn (q 0) 1 (sigma (q 1) (q 2) (q 3)) = turn (q 0) s b := by
    simp only [turn,hv,Complex.ofReal_one,one_mul,smul_smul,mul_comm Complex.I]
  refine ⟨b,q 0,s,hb,?_,by rw [hsq]; unfold t; linarith,he⟩
  rw [he,turn,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,trace_add,
    trace_smul,trace_smul,hr.2] at hp
  simp [hs] at hp
  exact Complex.ext hp (trace_real hr hb.1)

theorem z_formula (z : Circle) : rotZ z = turn z.val.re z.val.im pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotZ,turn,pauliZ,Matrix.one_apply,diagonal_apply,pick,Complex.star_def]

/-- A homogeneous equation in Re(t²), Im(t²), including both coefficients zero. -/
theorem choose_t (A : Single) :
    ∃ t : Circle, (trace (A * (rotZ t * rotZ t))).im = 0 := by
  obtain ⟨c,s,hu,h⟩ := Junction.circle_choice A.trace.im (trace (A * pauliZ)).re
  let z : Circle := ⟨(c:ℂ)+s*Complex.I, by
    have hn : ‖(c:ℂ)+s*Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_add_mul_I,hu]
    nlinarith [norm_nonneg ((c:ℂ)+s*Complex.I)]⟩
  obtain ⟨t,ht⟩ := Rotation.circle_root z
  have he : times t t = z := Subtype.ext ht
  refine ⟨t,?_⟩
  rw [rotZ_mul,he,z_formula,turn,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_smul,trace_smul]
  simp [z]
  linarith

theorem cov_axis {b V : Single} (hb : Axis b) (hv : Un V) : Axis (cov V b) :=
  ⟨⟨cov_h hb.1.1,(cov_trace hv b).trans hb.1.2⟩,(cov_det hv b).trans hb.2⟩

theorem cov_turn {V : Single} (hv : Un V) (c s : ℝ) (b : Single) :
    cov V (turn c s b) = turn c s (cov V b) := by
  rw [cov,turn,turn,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,
    show Vᴴ * V = 1 from hv,cov]

/-- This result also permits a nonzero trace of Q. -/
theorem tilt {Q r : Single} (hq : Q ∈ SU B) (hr : Vec r) :
    ∃ (t : Circle) (b : Single) (c s : ℝ), Axis b ∧
      trace (r * cov (rotZ t) b) = 0 ∧ c^2+s^2 = 1 ∧
      rotZ t * Qᴴ * rotZ t = turn c s b := by
  obtain ⟨t,ht⟩ := choose_t (r * Qᴴ)
  rw [Matrix.mul_assoc] at ht
  have hx := (SU B).mul_mem (adj hq) ((SU B).mul_mem (zu t) (zu t))
  obtain ⟨b,c,s,hb,he,hu,hs⟩ := split hr hx ht
  have hv := z_unit t
  refine ⟨t,cov (rotZ t)ᴴ b,c,s,cov_axis hb hv.adj,?_,hu,?_⟩
  · rw [← cov_cov,show (rotZ t)ᴴ * rotZ t = 1 from hv,cov,conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one,he]
  rw [← cov_turn hv.adj,← hs,cov,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,hv.right,Matrix.mul_one]

theorem kron_adj (A : Single) :
    (A ⊗ₖ (1:Single))ᴴ = Aᴴ ⊗ₖ (1:Single) := by
  have ht : (A ⊗ₖ (1:Single))ᴴ = Aᴴ ⊗ₖ (1:Single)ᴴ := by
    ext i j
    simp only [conjTranspose_apply, kroneckerMap_apply, StarMul.star_mul]
    rw [mul_comm]
  rw [ht,conjTranspose_one]

theorem tilted_pair {U W : Pair} {Q b : Single} {c s : ℝ} (hw : Un W)
    (hq : Uᴴ * W = Q ⊗ₖ (1:Single)) (t : Circle)
    (he : rotZ t * Qᴴ * rotZ t = turn c s b) :
    U * (rotZ t ⊗ₖ (1:Single)) =
      W * ((rotZ t)ᴴ ⊗ₖ (1:Single)) * (turn c s b ⊗ₖ (1:Single)) := by
  have h := congrArg Matrix.conjTranspose hq
  rw [conjTranspose_mul,conjTranspose_conjTranspose,kron_adj] at h
  have hU : U = W * (Qᴴ ⊗ₖ (1:Single)) := by rw [← h,← Matrix.mul_assoc,hw.right,Matrix.one_mul]
  rw [hU,← he,Matrix.mul_assoc,Matrix.mul_assoc W,← mul_kronecker_mul,
    ← mul_kronecker_mul,← Matrix.mul_assoc (rotZ t)ᴴ,← Matrix.mul_assoc,
    show (rotZ t)ᴴ * rotZ t = 1 from z_unit t,Matrix.one_mul,Matrix.one_mul]

theorem tilted_axis (W : Pair) (t : Circle) (b : Single) :
    W * ((rotZ t)ᴴ ⊗ₖ (1:Single)) * (b ⊗ₖ (1:Single)) *
      (W * ((rotZ t)ᴴ ⊗ₖ (1:Single)))ᴴ = W * (cov (rotZ t) b ⊗ₖ (1:Single)) * Wᴴ := by
  rw [conjTranspose_mul,kron_adj,conjTranspose_conjTranspose,
    Matrix.mul_assoc W,← mul_kronecker_mul,← Matrix.mul_assoc _ _ Wᴴ,
    Matrix.mul_assoc W,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,cov]

/-- The last right phase. The argument 'plane' is the conclusion of (9.8). -/
theorem complete {U W : Pair} {Q : Single}
    (hu : U ∈ SU P) (hw : W ∈ SU P) (hq : Q ∈ SU B)
    (he : Uᴴ * W = Q ⊗ₖ (1:Single))
    (plane : ∃ r : Single, Axis r ∧ ∀ b : Single, Axis b → trace (r * b) = 0 →
      ∃ v d w : Single, Vec v ∧ Axis d ∧ Vec w ∧ trace (v * d) = 0 ∧
        W * (b ⊗ₖ (1:Single)) * Wᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w) :
    ∃ (t : Circle) (b v d w : Single) (c s : ℝ),
      let P' := U * (rotZ t ⊗ₖ (1:Single))
      let W' := W * ((rotZ t)ᴴ ⊗ₖ (1:Single))
      P' ∈ SU P ∧ W' ∈ SU P ∧ Axis b ∧ Vec v ∧ Axis d ∧ Vec w ∧
      trace (v * d) = 0 ∧ c^2+s^2=1 ∧
      P' = W' * (turn c s b ⊗ₖ (1:Single)) ∧
      W' * (b ⊗ₖ (1:Single)) * W'ᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w := by
  obtain ⟨r,hr,hor⟩ := plane
  obtain ⟨t,b,c,s,hb,hp,hcs,hq'⟩ := tilt hq hr.1
  obtain ⟨v,d,w,hv,hd,hw',ho,hh⟩ := hor _ (cov_axis hb (z_unit t)) hp
  exact ⟨t,b,v,d,w,c,s,(SU P).mul_mem hu (tensor_su (zu t) (SU B).one_mem),
    (SU P).mul_mem hw (tensor_su (adj (zu t)) (SU B).one_mem),hb,hv,hd,hw',ho,hcs,
    tilted_pair (uu hw) he t hq',(tilted_axis W t b).trans hh⟩

/-- From the spin-trace condition (9.7) through the exact recovery (9.10). -/
theorem from_trace {U W : Pair} {Q : Single}
    (hu : U ∈ SU P) (hw : W ∈ SU P) (hq : Q ∈ SU B)
    (he : Uᴴ * W = Q ⊗ₖ (1:Single))
    (ht : (trace (Wᴴ * (LeftBorder.J * (Wᴴ)ᵀ * LeftBorder.J))).im = 0) :
    ∃ (t : Circle) (b v d w : Single) (c s : ℝ),
      let P' := U * (rotZ t ⊗ₖ (1:Single))
      let W' := W * ((rotZ t)ᴴ ⊗ₖ (1:Single))
      P' ∈ SU P ∧ W' ∈ SU P ∧ Axis b ∧ Vec v ∧ Axis d ∧ Vec w ∧
      trace (v * d) = 0 ∧ c^2+s^2=1 ∧
      P' = W' * (turn c s b ⊗ₖ (1:Single)) ∧
      W' * (b ⊗ₖ (1:Single)) * W'ᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w :=
  complete hu hw hq he (RightPlane.direction hw ht)

end SU8.RightTilt
