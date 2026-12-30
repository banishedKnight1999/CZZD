import SU8.Reconstruct

/-!
The sphere product in Section 2 as an actual topological parameter space.
The local coordinates are in order w,x,y,z for the full gate and w,x,y
for a gate with zero z coordinate. No target, layout table, or global
phase parameter is passed to the evaluation map.
-/
open Matrix SU8.Word SU8.Reconstruct
noncomputable section
namespace SU8.PhysicalAudit

abbrev Sphere (n : ℕ) := {u : Fin (n+1) → ℝ // ∑ i, u i ^ 2 = 1}

abbrev Domain := (Fin 4 → Sphere 3) × (Fin 13 → Sphere 2) × (Fin 25 → Sphere 1)

def fullEquiv : Full ≃ Sphere 3 where
  toFun q := ⟨![q.val.1.re,q.val.2.im,q.val.2.re,q.val.1.im], by
    have h := q.property
    rw [Complex.normSq_apply,Complex.normSq_apply] at h
    simp [Fin.sum_univ_four];linear_combination h⟩
  invFun q := ⟨(⟨q.val 0,q.val 3⟩, ⟨q.val 2,q.val 1⟩), by
    have h := q.property
    rw [Fin.sum_univ_four] at h
    simp [Complex.normSq_apply];linear_combination h⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext i;fin_cases i <;> rfl

def reducedEquiv : Reduced ≃ Sphere 2 where
  toFun q := ⟨![q.val.1,q.val.2.im,q.val.2.re], by
    have h := q.property
    rw [Complex.normSq_apply] at h
    simp [Fin.sum_univ_three];linear_combination h⟩
  invFun q := ⟨(q.val 0,⟨q.val 2,q.val 1⟩), by
    have h := q.property
    rw [Fin.sum_univ_three] at h
    simp [Complex.normSq_apply];linear_combination h⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext i;fin_cases i <;> rfl

def circleEquiv : Circle ≃ Sphere 1 where
  toFun q := ⟨![q.val.re,q.val.im], by
    have h := Complex.sq_norm q.val
    rw [q.property,one_pow,Complex.normSq_apply] at h
    simpa [Fin.sum_univ_two,pow_two] using h.symm⟩
  invFun q := ⟨⟨q.val 0,q.val 1⟩, by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
    simpa [Fin.sum_univ_two,pow_two] using q.property⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext i;fin_cases i <;> rfl

def fullSphere : Full ≃ₜ Sphere 3 := by
  letI : CompactSpace Full := compactFull
  apply Continuous.homeoOfEquivCompactToT2 (f:=fullEquiv)
  apply Continuous.subtype_mk
  apply continuous_pi;intro i;fin_cases i <;> simp <;> fun_prop

def reducedSphere : Reduced ≃ₜ Sphere 2 := by
  letI : CompactSpace Reduced := compactReduced
  apply Continuous.homeoOfEquivCompactToT2 (f:=reducedEquiv)
  apply Continuous.subtype_mk
  apply continuous_pi;intro i;fin_cases i <;> simp <;> fun_prop

def circleSphere : Circle ≃ₜ Sphere 1 := by
  letI : CompactSpace Circle := compactCircle
  apply Continuous.homeoOfEquivCompactToT2 (f:=circleEquiv)
  apply Continuous.subtype_mk
  apply continuous_pi;intro i;fin_cases i <;> simp <;> fun_prop

def split4 (X : Type) [TopologicalSpace X] :
    (Fin 4 → X) ≃ₜ X × X × X × X :=
  ((Fin.appendHomeomorph 2 2).symm.trans
      (Homeomorph.finTwoArrow.prodCongr Homeomorph.finTwoArrow)).trans
    (Homeomorph.prodAssoc _ _ _)

def split25 : (Fin 25 → Circle) ≃ₜ
    (Circle × Circle × Circle × Circle) × (Fin 6 → Circle) × (Fin 7 → Circle) × (Fin 8 → Circle) :=
  (Fin.appendHomeomorph 4 21).symm.trans ((split4 Circle).prodCongr
    ((Fin.appendHomeomorph 6 15).symm.trans ((Homeomorph.refl _).prodCongr
      (Fin.appendHomeomorph 7 8).symm)))

def tuple {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (h : X ≃ₜ Y) : (Fin n → X) ≃ₜ (Fin n → Y) :=
  Homeomorph.piCongrRight (fun _ => h)

def groupFields : Domain ≃ₜ Param :=
  (((tuple 4 fullSphere.symm).trans (split4 Full)).prodCongr
    ((((tuple 13 reducedSphere.symm).trans (Fin.appendHomeomorph 8 5).symm).prodCongr
       ((tuple 25 circleSphere.symm).trans split25)).trans
      (Homeomorph.prodAssoc _ _ _)))

def layoutEquiv : Param ≃ QIS63 where
  toFun := layout
  invFun x := ((x.in1,x.mid3,x.out2,x.out3),x.v2,x.v3,
    (x.outY,x.outZ,x.y6,x.y7),x.p12,x.p13,x.p23)
  left_inv _ := rfl
  right_inv _ := rfl

def fields : Domain ≃ QIS63 := groupFields.toEquiv.trans layoutEquiv

theorem domain_exact : Set.range (fun p => decode (fields p)) = Set.range decode := by
  ext U
  constructor
  · rintro ⟨p,rfl⟩;exact ⟨fields p,rfl⟩
  · rintro ⟨x,rfl⟩;exact ⟨fields.symm x,congrArg decode (fields.apply_symm_apply x)⟩

theorem domain_continuous : Continuous (fun p => decode (fields p)) :=
  (continuous_program 8).comp groupFields.continuous

theorem domain_compact : CompactSpace Domain := by
  letI : CompactSpace Full := compactFull
  letI : CompactSpace Reduced := compactReduced
  letI : CompactSpace Circle := compactCircle
  exact groupFields.symm.compactSpace

theorem coordinate_count :
    Fintype.card T = 8 ∧
    Fintype.card (Fin 4) * 3 + Fintype.card (Fin 13) * 2 + Fintype.card (Fin 25) * 1 =
      (Fintype.card T)^2 - 1 ∧ (Fintype.card T)^2 - 1 = 63 := by
  norm_num [dim]

end SU8.PhysicalAudit
