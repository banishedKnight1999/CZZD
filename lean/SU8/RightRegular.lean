import SU8.RightExpansion

open Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber SU8.RightLayers SU8.Selection
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1200000

theorem central_su (x y z : S1) : central x y z ∈ SU P := by
  rw [← central_exact,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose,
    pair_det,signs_prod]
  have hu : Un (diagonal (signs x y z)) := by
    apply (diag_un _).2
    intro i;fin_cases i <;> simp [signs,quad2,quad3,norm_mul,x.property,y.property,z.property]
  refine ⟨?_,rfl⟩
  rw [toPair,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magicᴴ magic,magic_gram,Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _)ᴴ (diagonal _),show (diagonal (signs x y z))ᴴ * diagonal (signs x y z) = 1 from hu,Matrix.one_mul,magic_cogram]

theorem family_su {s : Col} {R L M : Single} (hR : R ∈ SU B)
    (hL : L ∈ SU B) (hM : M ∈ SU B) (hu : dot s s = 1) (x y z : S1) :
    family s R L M x y z ∈ SU P :=
  (SU P).mul_mem ((SU P).mul_mem
    (tensor_su ((SU B).mul_mem (adj hR) (rowQ_su s hu)) hL)
    (central_su x y z)) (tensor_su hR hM)

theorem cancel_phase {p : ℂ} (hp : ‖p‖=1) {L M : Single} (hL : L ∈ SU B)
    (hM : M ∈ SU B) (C : Single) :
    (L * (p • C) * M)ᴴ * (L * (p • C) * M) = cov M (Cᴴ*C) ∧
    (L * (p • C) * M) * (L * (p • C) * M)ᴴ = L * (C*Cᴴ) * Lᴴ := by
  have hu := uu hL
  have hv := uu hM
  simp only [cov,conjTranspose_mul,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,Complex.star_def,Matrix.mul_assoc]
  rw [norm_cancel hp,mul_comm p, norm_cancel hp,one_smul,one_smul,
    ← Matrix.mul_assoc Lᴴ L,show Lᴴ * L = 1 from hu,Matrix.one_mul,
    ← Matrix.mul_assoc M Mᴴ,hv.right,Matrix.one_mul]
  exact ⟨rfl,rfl⟩

theorem rephase {p : ℂ} (hp : ‖p‖=1) {L M : Single} (hL : L ∈ SU B)
    (hM : M ∈ SU B) (C r : Single) (h : C*Cᴴ*r=r*(Cᴴ*C)) :
    (L*(p • C)*M)*(L*(p • C)*M)ᴴ*(L*r*M) =
      (L*r*M)*((L*(p • C)*M)ᴴ*(L*(p • C)*M)) := by
  obtain ⟨e,f⟩ := cancel_phase hp hL hM C
  rw [e,f]
  simp only [cov,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Lᴴ L,show Lᴴ*L=1 from uu hL,Matrix.one_mul,
    ← Matrix.mul_assoc M Mᴴ,(uu hM).right,Matrix.one_mul,
    ← Matrix.mul_assoc Cᴴ r,← Matrix.mul_assoc C,← Matrix.mul_assoc C,
    h,Matrix.mul_assoc,Matrix.mul_assoc]

theorem rephase_trace {p : ℂ} (hp : ‖p‖=1) {L M : Single} (hL : L ∈ SU B)
    (hM : M ∈ SU B) (C D r : Single)
    (h : (trace (M*L*r*(Cᴴ*C-Dᴴ*D))).im = 0) :
    (trace (L*r*M*((L*(p • C)*M)ᴴ*(L*(p • C)*M) -
      (L*(p • D)*M)ᴴ*(L*(p • D)*M)))).im = 0 := by
  rw [(cancel_phase hp hL hM C).1,(cancel_phase hp hL hM D).1,cov,cov,
    ← Matrix.sub_mul,← Matrix.mul_sub]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [← Matrix.mul_assoc M Mᴴ,(uu hM).right,Matrix.one_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,trace_mul_comm]
  simpa only [Matrix.mul_assoc] using h

theorem regular_bare_formula {X Y s t : Col}
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → minor X Y i j ≠ 0)
    (hp : ∃ κ, ∀ i, 2*X i*Y i = κ)
    (a b : ℝ) (hc : a^2+b^2=1) (hR : dot (scalarRow t) (cof s (rd X Y a b)) = 0) :
    let w := projected s (ru X Y a b) (rd X Y a b)
    let r := quatW (normalize4 (shared s (ru X Y a b) (rd X Y a b)))
    dot w w = 1 ∧ dot s w = 0 ∧ r ∈ SU B ∧
      (let C := raw s w X Y
       let D := raw s (-w) X Y
       C*Cᴴ*r=r*(Cᴴ*C) ∧ D*Dᴴ*r=r*(Dᴴ*D) ∧
       (trace (quatW t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D) := by
  let u := ru X Y a b
  let d := rd X Y a b
  have hd' : ∀ i j, i ≠ j → d i*u j - u i*d j ≠ 0 := by
    intro i j hij
    rw [show d i*u j - u i*d j = minor X Y i j from
      determinant_rotated _ _ _ _ _ _ hc]
    exact hd i j hij
  obtain ⟨κ,hk⟩ := hp
  have hp' := phase_law_rotated u d a b κ hc (by
    intro i
    have h1 : a*u i+b*d i=X i := by unfold u d ru rd;linear_combination X i*hc
    have h2 : b*u i-a*d i=Y i := by unfold u d ru rd;linear_combination Y i*hc
    rw [h1,h2,hk])
  let w := projected s u d
  let r := quatW (normalize4 (shared s u d))
  obtain ⟨hw,ho,hr,hC,hD,hT,hg⟩ := bare_formula s u d t _ hs hu hd' ⟨_,_,_,hp'⟩ rfl hR
  let p : ℂ := (a:ℂ)+(b:ℂ)*Complex.I
  have hn : conj p * p = 1 := by
    apply Complex.ext <;> simp [p,pow_two] <;> first | ring1 | (rw [← sq,← sq,hc])
  have h1 (A : Single) : (p • A)ᴴ * (p • A) = Aᴴ*A := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
      hn,one_smul]
  have h2 (A : Single) : (p • A) * (p • A)ᴴ = A*Aᴴ := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
      mul_comm p,hn,one_smul]
  refine ⟨hw,ho,hr,?_⟩
  dsimp only
  rw [raw_rot _ _ _ _ a b hc,raw_rot _ _ _ _ a b hc,h1,h1,h2,h2]
  exact ⟨hC,hD,hT,hg⟩

theorem regular_bare {X Y s t : Col}
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → minor X Y i j ≠ 0)
    (hp : ∃ κ, ∀ i, 2*X i*Y i = κ) :
    ∃ w : Col, ∃ r : Single, dot w w = 1 ∧ dot s w = 0 ∧ r ∈ SU B ∧
      (let C := raw s w X Y
       let D := raw s (-w) X Y
       C*Cᴴ*r=r*(Cᴴ*C) ∧ D*Dᴴ*r=r*(Dᴴ*D) ∧
       (trace (quatW t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D) := by
  obtain ⟨a,b,hc,hR⟩ := root s X Y (scalarRow t)
  exact ⟨_,_,regular_bare_formula hs hu hd hp a b hc hR⟩

/-- The two witnesses of the alignment test, retained for gate extraction. -/
def aligned (H : Pair) (A r : Single) : Prop :=
  A ∈ SU B ∧ r ∈ SU B ∧
    (let K := (Aᴴ ⊗ₖ (1:Single))*H*(A ⊗ₖ (1:Single))
     let C := K.submatrix (Prod.mk (0:B)) (Prod.mk (0:B))
     let D := K.submatrix (Prod.mk (1:B)) (Prod.mk (1:B))
     (C*Cᴴ)*r = r*(Cᴴ*C) ∧ (D*Dᴴ)*r = r*(Dᴴ*D) ∧
       (trace (r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D)

theorem aligned_of_bare {s w t : Col} {R L M A r : Single}
    (hR : R ∈ SU B) (hL : L ∈ SU B) (hM : M ∈ SU B) (ht : M * L = quatW t)
    (x y z : S1) (hA : A ∈ SU B) (hr : r ∈ SU B)
    (h : ∀ i, cov A (rowQ s * eqt i) 0 0 = (s i:ℂ) + (w i:ℂ)*Complex.I ∧
           cov A (rowQ s * eqt i) 1 1 = (s i:ℂ) + ((-w) i:ℂ)*Complex.I)
    (data : let C := raw s w (xr x y z) (yi x y z)
            let D := raw s (-w) (xr x y z) (yi x y z)
            C*Cᴴ*r=r*(Cᴴ*C) ∧ D*Dᴴ*r=r*(Dᴴ*D) ∧
            (trace (quatW t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D) :
    aligned (family s R L M x y z) (Rᴴ * A) (L * r * M) := by
  obtain ⟨hC,hD,hT,hg⟩ := data
  refine ⟨(SU B).mul_mem (adj hR) hA,
      (SU B).mul_mem ((SU B).mul_mem hL hr) hM,?_⟩
  dsimp only
  rw [gather hR 0 (fun i => (h i).1),gather hR 1 (w:=-w) (fun i => (h i).2)]
  have hp : ‖(1:ℂ)‖=1 := norm_one
  rw [← ht] at hT
  have eC := rephase hp hL hM _ _ hC
  have eD := rephase hp hL hM _ _ hD
  have eT := rephase_trace hp hL hM _ _ _ hT
  have eG := cov_neq (uu hM) hg
  rw [← (cancel_phase hp hL hM _).1,← (cancel_phase hp hL hM _).1] at eG
  simp only [one_smul] at eC eD eT eG
  exact ⟨eC,eD,eT,eG⟩

theorem regular {s : Col} {R L M : Single} (hR : R ∈ SU B)
    (hL : L ∈ SU B) (hM : M ∈ SU B) (hu : dot s s = 1)
    (hs : ∀ i, s i ≠ 0) (x y z : S1)
    (hd : ∀ i j, i ≠ j → minor (xr x y z) (yi x y z) i j ≠ 0) :
    good (family s R L M x y z) := by
  obtain ⟨t,_,ht⟩ := quatW_exists ((SU B).mul_mem hM hL)
  obtain ⟨w,r,hw,ho,hr,hC,hD,hT,hg⟩ := regular_bare (t:=t) hs hu hd (phase_common x y z)
  obtain ⟨A,hA,h⟩ := spectator s w hu hw ho
  exact ⟨_,_,aligned_of_bare hR hL hM ht x y z hA hr h ⟨hC,hD,hT,hg⟩⟩

end SU8.RightAlignment
