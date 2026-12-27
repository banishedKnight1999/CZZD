import SU8.RightDiag
import SU8.LeftBorder
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

theorem lp (l : Layer) : l.pos ∈ SU P :=
  (SU P).mul_mem ((SU P).mul_mem (tensor_su (zu l.x) (zu l.y)) (LeftBorder.zzSU l.z))
    (tensor_su l.ha l.hb)
theorem ln (l : Layer) : l.neg ∈ SU P :=
  (SU P).mul_mem ((SU P).mul_mem (tensor_su (zu _) (zu _)) (LeftBorder.zzSU l.z))
    (tensor_su l.ha l.hb)
theorem blk_mul (X Y : Pair) (i j : B) :
    blk (X*Y) i j = blk X i 0 * blk Y 0 j + blk X i 1 * blk Y 1 j := by
  ext a b
  simp [blk,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem blk_adj (X : Pair) (i j : B) : blk Xᴴ i j = (blk X j i)ᴴ := rfl
theorem blk_one (i : B) : blk 1 i i = 1 := by
  ext a b
  simp [blk,Matrix.one_apply]
theorem row00 {X : Pair} (h : Un X) :
    blk X 0 0 * (blk X 0 0)ᴴ + blk X 0 1 * (blk X 0 1)ᴴ = 1 := by
  simpa only [blk_one,blk_mul,blk_adj] using congrArg (fun Y => blk Y 0 0) h.right
theorem row11 {X : Pair} (h : Un X) :
    blk X 1 0 * (blk X 1 0)ᴴ + blk X 1 1 * (blk X 1 1)ᴴ = 1 := by
  simpa only [blk_one,blk_mul,blk_adj] using congrArg (fun Y => blk Y 1 1) h.right
theorem col00 {X : Pair} (h : Un X) :
    (blk X 0 0)ᴴ * blk X 0 0 + (blk X 1 0)ᴴ * blk X 1 0 = 1 := by
  simpa only [blk_one,blk_mul,blk_adj] using congrArg (fun Y => blk Y 0 0) (show Xᴴ*X=1 from h)
theorem col11 {X : Pair} (h : Un X) :
    (blk X 0 1)ᴴ * blk X 0 1 + (blk X 1 1)ᴴ * blk X 1 1 = 1 := by
  simpa only [blk_one,blk_mul,blk_adj] using congrArg (fun Y => blk Y 1 1) (show Xᴴ*X=1 from h)


theorem det_1 (X : Single) : (1-X).det = 1 - X.trace + X.det := by
  rw [det_fin_two,tr2,det_fin_two]
  simp [Matrix.one_apply]
  ring

theorem spec {K : Pair} (h : Un K) :
    let X := (blk K 0 0)ᴴ * blk K 0 0
    let Y := (blk K 1 1)ᴴ * blk K 1 1
    X.trace = Y.trace ∧ X.det = Y.det := by
  have h1 := eq_sub_of_add_eq (row00 h)
  have h2 := eq_sub_of_add_eq' (col11 h)
  simp only
  rw [trace_mul_comm,det_mul,mul_comm,← det_mul,h1,h2,
    trace_sub,trace_sub,trace_mul_comm,det_1,det_1,trace_mul_comm,det_mul,det_mul]
  exact ⟨rfl, by rw [mul_comm]⟩

theorem blk_left (V : Single) (X : Pair) (i j : B) :
    blk (((1:Single) ⊗ₖ V)*X) i j = V * blk X i j := by
  ext a b
  simp [blk,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem blk_right (V : Single) (X : Pair) (i j : B) :
    blk (X*((1:Single) ⊗ₖ V)) i j = blk X i j * V := by
  ext a b
  simp [blk,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem blk_z (z : Circle) (i j : B) :
    blk (zz2 z) i j =
    if i=j then (if i=0 then rotZ z else (rotZ z)ᴴ) else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [diagonal_apply,blk,zz2,rotZ,pick,Complex.star_def] <;> (intro h;contradiction)

theorem blk_zz (z : Circle) (X : Pair) (i : B) :
    blk (zz2 z * X * (zz2 z)ᴴ) i i =
      cov (if i=0 then (rotZ z)ᴴ else rotZ z) (blk X i i) := by
  fin_cases i <;> simp [blk_mul,blk_adj,blk_z,cov]


theorem centralizer {K : Pair} (hk : Un K) {G : Single}
    (h0 : (blk K 0 0)ᴴ * blk K 0 0 = G) (h1 : blk K 0 0 * (blk K 0 0)ᴴ = G)
    (h2 : (blk K 1 1)ᴴ * blk K 1 1 = G) (h3 : blk K 1 1 * (blk K 1 1)ᴴ = G) :
    ∀ i j, blk K i j * G = G * blk K i j := by
  intro i j
  have r0 := row00 hk
  have r1 := row11 hk
  have c0 := col00 hk
  have c1 := col11 hk
  rw [h0] at c0
  rw [h1] at r0
  rw [h2] at c1
  rw [h3] at r1
  have v {X : Single} (a : Xᴴ*X=G) (b : X*Xᴴ=G) : X*G=G*X := by
    exact (congrArg (X * ·) a.symm).trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * X) b))
  have w {X : Single} (a : G=1-Xᴴ*X) (b : G=1-X*Xᴴ) : X*G=G*X := by
    conv_lhs => rw [a]
    conv_rhs => rw [b]
    simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  fin_cases i <;> fin_cases j
  · exact v h0 h1
  · exact w (eq_sub_of_add_eq' c1) (eq_sub_of_add_eq r0)
  · exact w (eq_sub_of_add_eq c0) (eq_sub_of_add_eq' r1)
  · exact v h2 h3


theorem cov_star (V X : Single) : (cov V X)ᴴ = cov V Xᴴ := by
  simp [cov,Matrix.mul_assoc]

theorem sandwich {C r V J : Single} (hv : Un V) (hj : Un J)
    (hr : cov V r = Jᴴ * Jᴴ) (hc : (C*Cᴴ)*r=r*(Cᴴ*C)) :
    let T := J * cov V C * J
    Tᴴ*T = cov J (cov V (Cᴴ*C)) ∧ T*Tᴴ = cov J (cov V (Cᴴ*C)) := by
  have h := congrArg (cov V) hc
  rw [cov_mul hv,cov_mul hv r,hr,cov_mul hv C,cov_mul hv Cᴴ,← cov_star] at h
  simp only [conjTranspose_mul,cov_mul hv Cᴴ,← cov_star]
  constructor
  · unfold cov
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J,show Jᴴ*J=1 from hj,Matrix.one_mul]
  · have e := congrArg (fun M : Single => J * M * J) h
    dsimp only at e
    simp only [Matrix.mul_assoc] at e ⊢
    rw [show Jᴴ*J=1 from hj,Matrix.mul_one,← Matrix.mul_assoc J Jᴴ,hj.right,Matrix.one_mul] at e
    rw [← Matrix.mul_assoc J Jᴴ,hj.right,Matrix.one_mul]
    simpa only [cov,Matrix.mul_assoc] using e

theorem aligned {C r V J E : Single} (hv : Un V) (hj : Un J) (he : Un E)
    (hr : cov V r = Jᴴ * Jᴴ) (hc : (C*Cᴴ)*r=r*(Cᴴ*C)) :
    let T := cov E (J * cov V C * J)
    Tᴴ*T = cov E (cov J (cov V (Cᴴ*C))) ∧ T*Tᴴ = cov E (cov J (cov V (Cᴴ*C))) := by
  obtain ⟨a,b⟩ := sandwich hv hj hr hc
  simp only [cov_star,← cov_mul he,a,b,and_self]

theorem z_sqrt (z : Circle) : ∃ j : Circle, rotZ z = (rotZ j)ᴴ * (rotZ j)ᴴ := by
  obtain ⟨k,hk⟩ := Rotation.circle_root z
  refine ⟨flip k,?_⟩
  rw [← z_adjoint,conjTranspose_conjTranspose,rotZ_mul,
    show times k k = z from Subtype.ext hk]


theorem joint_diag {X Y r : Single} (hr : r ∈ SU B)
    (hx : Xᴴ=X) (hy : Yᴴ=Y) (ht : X.trace=Y.trace) (hd : X.det=Y.det)
    (hm : (r*(X-Y)).trace.im = 0) (hne : X ≠ Y) :
    ∃ (V : Single) (j d : Circle), V ∈ SU B ∧ cov V r = (rotZ j)ᴴ * (rotZ j)ᴴ ∧
      cov (rotZ d)ᴴ (cov (rotZ j) (cov V X)) = cov (rotZ d) (cov (rotZ j) (cov V Y)) ∧
      ¬ Sc (cov (rotZ d)ᴴ (cov (rotZ j) (cov V X))) := by
  obtain ⟨V,z,hv,hz,he⟩ := proj_zero hr (X:=X-Y) (by rw [conjTranspose_sub,hx,hy])
    (by rw [trace_sub,ht,sub_self]) hm
  obtain ⟨j,hj⟩ := z_sqrt z
  rw [cov,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,sub_eq_zero] at he
  have ha : cov (rotZ j) (cov V X) 0 0 = cov (rotZ j) (cov V Y) 0 0 := by
    simp [cov,rotZ,diagonal_mul,mul_diagonal,he]
  obtain ⟨d,hd⟩ := phase_align (cov_h (cov_h hx)) (cov_h (cov_h hy))
    (by rw [cov_trace (z_unit _),cov_trace (z_unit _),cov_trace (uu hv),cov_trace (uu hv),ht])
    (by rw [cov_det (z_unit _),cov_det (z_unit _),cov_det (uu hv),cov_det (uu hv),hd]) ha
  refine ⟨V,j,d,hv,hz.trans hj,hd,?_⟩
  rintro ⟨c,hc⟩
  have e := cov_neq (z_unit j) (cov_neq (uu hv) hne)
  apply e
  apply (uncov (z_unit d).adj _).symm.trans
  rw [hc]
  apply Eq.trans _ (uncov (z_unit d) _)
  rw [← hd,hc]
  simp only [cov,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,conjTranspose_conjTranspose,
    (z_unit d).right,show (rotZ d)ᴴ*rotZ d = 1 from z_unit d]


theorem zz_comm (z x y : Circle) :
    (rotZ x ⊗ₖ rotZ y) * zz2 z = zz2 z * (rotZ x ⊗ₖ rotZ y) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases e : (a,b) = (c,d)
  · cases e
    simp [zz2,mul_diagonal,diagonal_mul,mul_comm]
  · simp [zz2,mul_diagonal,diagonal_mul,rotZ,diagonal_apply]
    by_cases h : a = c
    · simp [h,show b ≠ d by intro e';exact e (by rw [h,e'])]
    · simp [h]

def first (A V : Single) (ha : A ∈ SU B) (hv : V ∈ SU B) (j d : Circle) : Layer :=
  ⟨Aᴴ,Vᴴ,adj ha,adj hv,oneC,j,d⟩

theorem form_first {A V : Single} (ha : A ∈ SU B) (hv : V ∈ SU B) (j d : Circle)
    (H : Pair) (i : B) :
    let l := first A V ha hv j d
    let K := (Aᴴ ⊗ₖ (1:Single)) * H * (A ⊗ₖ (1:Single))
    blk (l.pos * H * l.negᴴ) i i = cov (if i=0 then (rotZ d)ᴴ else rotZ d)
      (rotZ j * cov V (blk K i i) * rotZ j) := by
  simp only [first,Layer.pos,Layer.neg,zz_comm]
  simp only [← z_adjoint,
    conjTranspose_mul,tensor_adj,conjTranspose_conjTranspose,rotZ_one,conjTranspose_one]
  have e : Aᴴ ⊗ₖ Vᴴ = ((1:Single) ⊗ₖ Vᴴ) * (Aᴴ ⊗ₖ (1:Single)) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have f : A ⊗ₖ V = (A ⊗ₖ (1:Single)) * ((1:Single) ⊗ₖ V) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  let K := (Aᴴ ⊗ₖ (1:Single)) * H * (A ⊗ₖ (1:Single))
  let L := ((1:Single) ⊗ₖ Vᴴ)*K*((1:Single) ⊗ₖ V)
  let M := ((1:Single) ⊗ₖ rotZ j)*L*((1:Single) ⊗ₖ rotZ j)
  apply Eq.trans (b:=blk (zz2 d * M * (zz2 d)ᴴ) i i)
  · rw [e,f];simp only [K,L,M,Matrix.mul_assoc]
  rw [blk_zz]
  simp only [M,L,blk_right,blk_left,cov,K]


/-- Equation (9.2). The Gram certificate gives simultaneous commutation
of all four blocks with a single nonscalar Hermitian matrix. -/
theorem aligned_layer {H : Pair} (hu : H ∈ SU P) (hg : RightAlignment.good H) :
    ∃ (l : Layer) (G : Single), l.x = oneC ∧ Gᴴ = G ∧ ¬ Sc G ∧
      ∀ i j : B, blk (l.pos*H*l.negᴴ) i j * G = G * blk (l.pos*H*l.negᴴ) i j := by
  obtain ⟨A,r,ha,hr,hc,hb,hm,hne⟩ := hg
  let K := (Aᴴ ⊗ₖ (1:Single)) * H * (A ⊗ₖ (1:Single))
  let C := blk K 0 0
  let D := blk K 1 1
  have hk : Un K := uu ((SU P).mul_mem ((SU P).mul_mem
    (tensor_su (adj ha) (SU B).one_mem) hu) (tensor_su ha (SU B).one_mem))
  obtain ⟨ht,hd⟩ := spec hk
  obtain ⟨V,j,d,hv,hz,he,hs⟩ := joint_diag (X:=Cᴴ*C) (Y:=Dᴴ*D)
    hr (by simp) (by simp) ht hd hm hne
  let l := first A V ha hv j d
  refine ⟨l,_,rfl,cov_h (cov_h (cov_h (by simp))),hs,?_⟩
  have h0 := aligned (uu hv) (z_unit j) (z_unit d).adj hz (C:=C) hc
  have h1 := aligned (uu hv) (z_unit j) (z_unit d) hz (C:=D) hb
  apply centralizer (((uu (lp l)).mul (uu hu)).mul (uu (ln l)).adj)
  · rw [form_first];exact h0.1
  · rw [form_first];exact h0.2
  · rw [form_first,he];exact h1.1
  · rw [form_first,he];exact h1.2

end SU8.RightLayers
