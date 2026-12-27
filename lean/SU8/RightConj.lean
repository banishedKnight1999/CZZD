import SU8.RightSpectator
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

theorem opposite (a b : Circle) (h : (rotZ a).trace = (rotZ b).trace) :
    b = a ∨ b = flip a := by
  have h1 := congrArg Complex.re h
  simp [tr2,rotZ,pick,Complex.star_def] at h1
  have ha : a.val.re^2+a.val.im^2=1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm]; simp [a.property]
  have hb : b.val.re^2+b.val.im^2=1 := by
    rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm]; simp [b.property]
  have hx : b.val.re = a.val.re := by linarith
  rw [hx] at hb
  have he : b.val.im = a.val.im ∨ b.val.im = -a.val.im :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  rcases he with he|he
  · exact Or.inl (Subtype.ext (Complex.ext hx he))
  · exact Or.inr (Subtype.ext (Complex.ext hx he))

theorem z_reverse (a : Circle) :
    cov (spin 0 1) (rotZ (flip a)) = rotZ a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cov,rotZ,Matrix.mul_apply,Fin.sum_univ_two,spin,pick,Reconstruct.flip,Complex.star_def]

theorem common_axis {U V : Single} (hu : U ∈ SU B) (hv : V ∈ SU B)
    (ht : U.trace = V.trace) :
    ∃ (A D : Single) (a : Circle), A ∈ SU B ∧ D ∈ SU B ∧
      cov A U = rotZ a ∧ cov D V = rotZ a := by
  obtain ⟨A,a,ha,ea⟩ := axis_diag hu
  obtain ⟨D,b,hd,ed⟩ := axis_diag hv
  rw [← cov_trace (uu ha),← cov_trace (uu hd) V,ea,ed] at ht
  rcases opposite a b ht with rfl|rfl
  · exact ⟨A,D,_,ha,hd,ea,ed⟩
  · refine ⟨A,D*spin 0 1,a,ha,(SU B).mul_mem hd (spin_su (by simp)),ea,?_⟩
    rw [cov_cov,ed,z_reverse]

def conjQ (A D : Single) (t : Circle) := D * rotZ t * Aᴴ

theorem z_comm (a b : Circle) : rotZ a * rotZ b = rotZ b * rotZ a := by
  rw [rotZ_mul,rotZ_mul,show times a b = times b a from Subtype.ext (mul_comm _ _)]

theorem conjugates {A D U V : Single} {a : Circle} (ha : A ∈ SU B) (hd : D ∈ SU B)
    (ea : cov A U = rotZ a) (ed : cov D V = rotZ a) (t : Circle) :
    conjQ A D t * U = V * conjQ A D t := by
  rw [← uncov (uu ha) U,← uncov (uu hd) V,ea,ed,conjQ,cov,cov,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A,show Aᴴ*A=1 from uu ha,Matrix.one_mul,
    ← Matrix.mul_assoc Dᴴ D,show Dᴴ*D=1 from uu hd,Matrix.one_mul,
    ← Matrix.mul_assoc (rotZ t),z_comm,Matrix.mul_assoc]


theorem z_split (t : Circle) :
    rotZ t = (t.val.re:ℂ) • rotZ oneC + (t.val.im:ℂ) • rotZ imaginary := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rotZ,oneC,imaginary,pick,Complex.star_def]

theorem q_split (A D : Single) (t : Circle) :
    conjQ A D t = (t.val.re:ℂ) • conjQ A D oneC + (t.val.im:ℂ) • conjQ A D imaginary := by
  unfold conjQ
  rw [z_split t,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]

def control (q : Single) := sectors q qᴴ

theorem control_split (x y : ℝ) (U V : Single) :
    control ((x:ℂ) • U + (y:ℂ) • V) = (x:ℂ) • control U + (y:ℂ) • control V := by
  ext i j
  simp [control,sectors,Complex.star_def];ring

def test (X : Pair) (q : Single) := (control q * X).trace.im

theorem test_split (A D : Single) (X : Pair) (t : Circle) :
    test X (conjQ A D t) =
      test X (conjQ A D oneC) * t.val.re + test X (conjQ A D imaginary) * t.val.im := by
  unfold test
  rw [q_split A D t,control_split,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_add,trace_smul,trace_smul]
  simp [mul_comm]

/-- The free circle of intertwiners replaces normalizing a projected vector.
No exceptional central case or spectral-gap assumption enters in (9.4). -/
theorem choose_q {U V : Single} (hu : U ∈ SU B) (hv : V ∈ SU B)
    (ht : U.trace = V.trace) (X : Pair) :
    ∃ q : Single, q ∈ SU B ∧ q * U = V * q ∧ test X q = 0 := by
  obtain ⟨A,D,a,ha,hd,ea,ed⟩ := common_axis hu hv ht
  obtain ⟨x,y,hu,he⟩ := Junction.circle_choice
    (test X (conjQ A D oneC)) (test X (conjQ A D imaginary))
  obtain ⟨z,hx,hy⟩ := LeftBorder.circle_of_sq _ _ hu
  refine ⟨conjQ A D z,(SU B).mul_mem ((SU B).mul_mem hd (zu z)) (adj ha),
    conjugates ha hd ea ed z,?_⟩
  rw [test_split,hx,hy,he]


theorem half_turn {q U V A : Single} {c : Circle}
    (ha : A ∈ SU B) (hq : cov A q = rotZ c * rotZ c) (he : q*U=V*q) :
    cov (rotZ c)ᴴ (cov A U) = cov (rotZ c) (cov A V) := by
  have h := congrArg (cov A) he
  rw [cov_mul (uu ha),cov_mul (uu ha) V,hq] at h
  have e := congrArg (fun X : Single => (rotZ c)ᴴ * X * (rotZ c)ᴴ) h
  simp only [Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc (rotZ c)ᴴ (rotZ c),show (rotZ c)ᴴ*rotZ c = 1 from z_unit c,
    Matrix.one_mul,(z_unit c).right,Matrix.mul_one] at e
  simpa only [cov,conjTranspose_conjTranspose,Matrix.mul_assoc] using e

theorem turn {U V A : Single} {c : Circle} (w : Circle)
    (he : cov (rotZ c)ᴴ (cov A U) = cov (rotZ c) (cov A V)) :
    zz2 c * (Aᴴ ⊗ₖ (1:Single)) * sectors (w.val • U) (conj w.val • V) *
        (A ⊗ₖ (1:Single)) * (zz2 c)ᴴ =
      cov (rotZ c) (cov A V) ⊗ₖ rotZ w := by
  rw [← Matrix.mul_one (cov (rotZ c) (cov A V)),← Matrix.one_mul (rotZ w),
    mul_kronecker_mul,← s_same,s_z,← s_same,← s_same,s_zz,sector_adj,
    mult,mult,mult,mult,mult,conjTranspose_conjTranspose]
  simp only [cov,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one]
  simp only [cov,Matrix.mul_assoc,conjTranspose_conjTranspose] at he
  rw [he]

theorem prep_half {q U V : Single} (hv : V ∈ SU B)
    (hq : q ∈ SU B) (he : q * U = V * q) (w : Circle) :
    ∃ (A T : Single) (c : Circle), A ∈ SU B ∧ T ∈ SU B ∧
      cov A q = rotZ c * rotZ c ∧
      zz2 c * (Aᴴ ⊗ₖ (1:Single)) * sectors (w.val • U) (conj w.val • V) *
        (A ⊗ₖ (1:Single)) * (zz2 c)ᴴ = T ⊗ₖ rotZ w := by
  obtain ⟨A,a,ha,h⟩ := axis_diag hq
  obtain ⟨c,hc⟩ := Rotation.circle_root a
  rw [← show times c c = a from Subtype.ext hc,← rotZ_mul] at h
  have hh := half_turn ha h he
  exact ⟨A,_,c,ha,su_cov (zu c) (su_cov ha hv),h,turn w hh⟩


theorem set_phase {T : Single} (ht : T ∈ SU B) (w : Circle) :
    ∃ (a b : Circle) (Q : Single), Q ∈ SU B ∧ Q.trace = 0 ∧
      (rotZ a ⊗ₖ rotZ b) * (T ⊗ₖ rotZ w) * (rotZ a ⊗ₖ rotZ b) =
      Q ⊗ₖ (1:Single) := by
  obtain ⟨a,ha⟩ := kill_trace _ (diag_bar ht)
  obtain ⟨b,hb⟩ := z_sqrt w
  refine ⟨a,b,_,(SU B).mul_mem ((SU B).mul_mem (zu a) ht) (zu a),ha,?_⟩
  rw [← mul_kronecker_mul,← mul_kronecker_mul,hb,
    ← Matrix.mul_assoc (rotZ b),(z_unit b).right,Matrix.one_mul,show (rotZ b)ᴴ*rotZ b=1 from z_unit b]

def second (A L : Single) (ha : A ∈ SU B) (hl : L ∈ SU B) (a b c : Circle) : Layer :=
  ⟨Aᴴ,Lᴴ,adj ha,adj hl,a,b,c⟩

theorem second_rel {A L : Single} (ha : A ∈ SU B) (hl : L ∈ SU B)
    (l : Layer) (a b c : Circle) (H : Pair) :
    let k := second A L ha hl a b c
    (k.pos*l.pos) * H * (k.neg*l.neg)ᴴ =
      (rotZ a ⊗ₖ rotZ b) * (zz2 c * (Aᴴ ⊗ₖ (1:Single)) * prep l L H *
          (A ⊗ₖ (1:Single)) * (zz2 c)ᴴ) * (rotZ a ⊗ₖ rotZ b) := by
  have e : Aᴴ ⊗ₖ Lᴴ = (Aᴴ ⊗ₖ (1:Single)) * ((1:Single) ⊗ₖ Lᴴ) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have f : A ⊗ₖ L = ((1:Single) ⊗ₖ L) * (A ⊗ₖ (1:Single)) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [second,Layer.pos,Layer.neg,prep,conjTranspose_mul,tensor_adj,
    ← z_adjoint,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [e,f];simp only [Matrix.mul_assoc]

end SU8.RightLayers
