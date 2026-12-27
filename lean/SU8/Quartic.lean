import SU8.Minor
import SU8.Global

/-!
# The two quartics of the singularity test

The outer variable of the bivariate polynomial is the input spinor
coordinate. Its coefficients are polynomials in the output coordinate.
Both coordinate axes are included by proving the leading-coefficient
formula for a 4 by 4 determinant of affine forms.
-/
open Matrix Polynomial SU8.Global SU8.Marker SU8.Elimination
noncomputable section
namespace SU8.Quartic

def compress (U : M8) (a b c d : ℂ) : M4 :=
  a • (c • U.toBlocks₁₁ + d • U.toBlocks₁₂) +
  b • (c • U.toBlocks₂₁ + d • U.toBlocks₂₂)

abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

section Affine
variable {R : Type*} [CommRing R]

def affine (A B : Mat R) : Mat R[X] :=
  Matrix.of fun i j => C (A i j) + C (B i j) * X

theorem entry_degree (A B : Mat R) (i j : Fin 4) :
    (affine A B i j).natDegree ≤ 1 := by
  simp only [affine,of_apply]
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]
    decide
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem det_degree (A B : Mat R) : (affine A B).det.natDegree ≤ 4 := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [← map_intCast (C : R →+* R[X])]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => entry_degree A B (σ i) i)
  simpa using h

theorem det_coeff_top (A B : Mat R) : (affine A B).det.coeff 4 = B.det := by
  rw [Matrix.det_apply',Matrix.det_apply',finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (C : R →+* R[X]),coeff_C_mul]
  have h := coeff_prod_of_natDegree_le Finset.univ (fun i => affine A B (σ i) i) 1
    (fun i _ => entry_degree A B (σ i) i)
  simp only [Finset.card_univ,Fintype.card_fin,mul_one] at h
  rw [h]
  simp [affine,coeff_add]

theorem det_eval (A B : Mat R) (x : R) :
    (affine A B).det.eval x = (A + x • B).det := by
  change (evalRingHom x) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (affine A B i j).eval x = _
  simp only [affine,of_apply,eval_add,eval_mul,eval_C,eval_X,add_apply,smul_apply,smul_eq_mul]
  rw [mul_comm]

theorem det_homogeneous (A B : Mat R) (a b x : R) (h : a*x = b) :
    (a • A + b • B).det = a^4 * (affine A B).det.eval x := by
  rw [det_eval,← h,MulAction.mul_smul,← smul_add,det_smul,Fintype.card_fin]

theorem expand_four {p : R[X]} (hp : p.natDegree ≤ 4) (x : R) :
    p.eval x = p.coeff 0 + x*p.coeff 1 + x^2*p.coeff 2 + x^3*p.coeff 3 + x^4*p.coeff 4 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [Finset.sum_range_succ]
  ring

end Affine

def hierarchy (U : M8) : Mat ℂ[X][X] :=
  affine (affine U.toBlocks₁₁ U.toBlocks₂₁) (affine U.toBlocks₁₂ U.toBlocks₂₂)

/-- The matrix F(i,j) in the order y^i x^j of the residue certificate. -/
def coefficients (U : M8) (i j : ℕ) : ℂ := (((hierarchy U).det.coeff j).coeff i)

def sliceMatrix (U : M8) (c d : ℂ) : Mat ℂ[X] :=
  affine (c • U.toBlocks₁₁ + d • U.toBlocks₁₂)
    (c • U.toBlocks₂₁ + d • U.toBlocks₂₂)

theorem slice_eq (U : M8) (c d : ℂ) :
    sliceMatrix U c d = C c • (affine U.toBlocks₁₁ U.toBlocks₂₁) +
      C d • (affine U.toBlocks₁₂ U.toBlocks₂₂) := by
  apply Matrix.ext; intro i j
  simp only [sliceMatrix,affine,of_apply,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,map_add,map_mul]
  ring


theorem outer_degree (U : M8) : (hierarchy U).det.natDegree ≤ 4 :=
  det_degree _ _

theorem inner_degree (U : M8) (c d : ℂ) : (sliceMatrix U c d).det.natDegree ≤ 4 :=
  det_degree _ _

theorem coeff_eval (U : M8) (i : ℕ) (x : ℂ) :
    ((hierarchy U).det.eval (C x)).coeff i =
      atLine 4 (coefficients U i) (some x) := by
  rw [expand_four (outer_degree U)]
  simp only [← map_pow,coeff_add,coeff_C_mul,atLine,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,coefficients]
  ring

theorem slice_zero (U : M8) (d : ℂ) (i : ℕ) :
    (sliceMatrix U 0 d).det.coeff i = d^4 * atLine 4 (coefficients U i) none := by
  rw [slice_eq,map_zero,zero_smul,zero_add,det_smul,Fintype.card_fin,← map_pow,
    coeff_C_mul,atLine,coefficients,hierarchy,det_coeff_top]

theorem slice_nonzero (U : M8) (c d : ℂ) (hc : c ≠ 0) (i : ℕ) :
    (sliceMatrix U c d).det.coeff i = c^4 * atLine 4 (coefficients U i) (some (d/c)) := by
  have ht : C c * C (d/c) = C d := by rw [← map_mul,mul_div_cancel₀ _ hc]
  rw [slice_eq,det_homogeneous _ _ (C c) (C d) (C (d/c)) ht,← map_pow,coeff_C_mul,
    ← coeff_eval]
  rfl

theorem output_first (U : M8) (t c d : ℂ) :
    let P := (sliceMatrix U c d).det
    (compress U 1 t c d).det = P.coeff 0 + t*P.coeff 1 + t^2*P.coeff 2 +
      t^3*P.coeff 3 + t^4*P.coeff 4 := by
  dsimp only
  rw [← expand_four (inner_degree U c d),sliceMatrix,det_eval,compress,one_smul]

theorem output_second (U : M8) (t c d : ℂ) :
    let P := (sliceMatrix U c d).det
    (compress U (-t) 1 c d).det = t^4*P.coeff 0 - t^3*P.coeff 1 +
      t^2*P.coeff 2 - t*P.coeff 3 + P.coeff 4 := by
  dsimp only
  by_cases ht : t = 0
  · subst t
    simp [compress,sliceMatrix,det_coeff_top]
  · have hx : (-t)*(1/(-t)) = 1 := mul_div_cancel₀ _ (neg_ne_zero.mpr ht)
    rw [compress,det_homogeneous _ _ _ _ _ hx]
    change (-t)^4 * (sliceMatrix U c d).det.eval (1/(-t)) = _
    rw [expand_four (inner_degree U c d)]
    let u := 1/(-t)
    let p := (sliceMatrix U c d).det
    have hs : t*u = -1 := by
      change t*(1/(-t)) = _
      rw [neg_mul] at hx
      exact neg_eq_iff_eq_neg.mp hx
    calc
      _ = t^4*p.coeff 0 + t^3*(t*u)*p.coeff 1 + t^2*(t*u)^2*p.coeff 2 +
          t*(t*u)^3*p.coeff 3 + (t*u)^4*p.coeff 4 := by
        dsimp only [p,u]
        ring
      _ = _ := by rw [hs];dsimp only [p];ring

theorem coefficient_forms (U : M8) (t c d : ℂ) :
    (compress U 1 t c d).det =
      (if c=0 then d^4*Minor.first (coefficients U) t none
       else c^4*Minor.first (coefficients U) t (some (d/c))) ∧
    (compress U (-t) 1 c d).det =
      (if c=0 then d^4*Minor.second (coefficients U) t none
       else c^4*Minor.second (coefficients U) t (some (d/c))) := by
  rw [output_first,output_second]
  by_cases hc : c = 0
  · subst c
    simp only [ite_true,slice_zero,Minor.first,Minor.second]
    constructor <;> ring
  · simp only [if_neg hc,slice_nonzero U c d hc,Minor.first,Minor.second]
    constructor <;> ring

theorem forms (U : M8) : ∃ F : ℕ → ℕ → ℂ, ∀ t c d : ℂ,
    (compress U 1 t c d).det =
      (if c=0 then d^4*Minor.first F t none else c^4*Minor.first F t (some (d/c))) ∧
    (compress U (-t) 1 c d).det =
      (if c=0 then d^4*Minor.second F t none else c^4*Minor.second F t (some (d/c))) :=
  ⟨coefficients U,coefficient_forms U⟩



/-- Both directions of the bidegree bound for the canonical F. This also
proves that the coefficient function has no arbitrary tail beyond 5 by 5. -/
theorem outside (U : M8) (i j : ℕ) (h : 4 < i ∨ 4 < j) :
    coefficients U i j = 0 := by
  by_cases hj : 4 < j
  · unfold coefficients
    rw [coeff_eq_zero_of_natDegree_lt ((outer_degree U).trans_lt hj),coeff_zero]
  have hi := h.resolve_right hj
  have hs : slice 4 (coefficients U i) = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_zero,eval_slice]
    have hz := coeff_eq_zero_of_natDegree_lt ((inner_degree U 1 x).trans_lt hi)
    rw [slice_nonzero U 1 x one_ne_zero i] at hz
    simpa using hz
  have he := congrArg (fun p : ℂ[X] => p.coeff j) hs
  simpa only [coeff_slice, if_pos (le_of_not_gt hj),coeff_zero] using he

theorem bidegree (U : M8) :
    (hierarchy U).det.natDegree ≤ 4 ∧
    ∀ j, ((hierarchy U).det.coeff j).natDegree ≤ 4 := by
  refine ⟨outer_degree U,fun j => natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  exact fun i hi => outside U i j (.inl hi)

section Interpolation
variable {K : Type*} [Field K]

theorem row_identity (F : ℕ → ℕ → K) (t x : K) :
    (slice 4 (fun i => (slice 4 (F i)).eval x)).eval t = Minor.first F t (some x) := by
  rw [eval_slice]
  simp only [atLine,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  simp only [Minor.first,eval_slice]
  ring

theorem slice_unique {f g : ℕ → K} {s : Finset K} (hs : s.card = 5)
    (h : ∀ x ∈ s, (slice 4 f).eval x = (slice 4 g).eval x)
    (i : ℕ) (hi : i ≤ 4) : f i = g i := by
  have hd (a : ℕ → K) : (slice 4 a).degree < (s.card : WithBot ℕ) := by
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show (slice 4 a).natDegree < s.card by rw [hs];exact (degree_slice 4 a).trans_lt (by decide))
  have he := eq_of_degrees_lt_of_eval_finset_eq s (hd f) (hd g) h
  have hh := congrArg (fun p : K[X] => p.coeff i) he
  simpa only [coeff_slice,if_pos hi] using hh

/-- The 25 samples in the residue certificate determine every coefficient.
The theorem is valid over the finite field as well as over ℂ. -/
theorem grid_unique {F G : ℕ → ℕ → K} {s r : Finset K}
    (hs : s.card = 5) (hr : r.card = 5)
    (h : ∀ t ∈ s, ∀ x ∈ r, Minor.first F t (some x) = Minor.first G t (some x))
    (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) : F i j = G i j := by
  apply slice_unique hr _ j hj
  intro x hx
  apply slice_unique (f := fun k => (slice 4 (F k)).eval x)
    (g := fun k => (slice 4 (G k)).eval x) hs _ i hi
  intro t ht
  rw [row_identity,row_identity,h t ht x hx]

end Interpolation


section Specialization
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficients before either embedding into ℂ or specialization to a residue
field. The arguments are the four blocks in row-major order. -/
def universal (A B D E : Mat R) (i j : ℕ) : R :=
  (((affine (affine A D) (affine B E)).det.coeff j).coeff i)

theorem canonical (U : M8) :
    coefficients U = universal U.toBlocks₁₁ U.toBlocks₁₂ U.toBlocks₂₁ U.toBlocks₂₂ := rfl

theorem map_affine (f : R →+* S) (A B : Mat R) :
    (mapRingHom f).mapMatrix (affine A B) = affine (f.mapMatrix A) (f.mapMatrix B) := by
  apply Matrix.ext
  intro i j
  change Polynomial.map f (C (A i j) + C (B i j) * X) = C (f (A i j)) + C (f (B i j))*X
  rw [Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_X]

theorem map_universal (f : R →+* S) (A B D E : Mat R) (i j : ℕ) :
    f (universal A B D E i j) =
      universal (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix D) (f.mapMatrix E) i j := by
  let M := affine (affine A D) (affine B E)
  have he : f (universal A B D E i j) =
      (((mapRingHom (mapRingHom f)) M.det).coeff j).coeff i := by
    change f ((M.det.coeff j).coeff i) =
      ((Polynomial.map (mapRingHom f) M.det).coeff j).coeff i
    rw [coeff_map]
    exact (coeff_map f i).symm
  rw [he,RingHom.map_det]
  unfold M
  rw [map_affine,map_affine,map_affine]
  rfl

theorem affine_substitute (A B D E : Mat R) (x : R) :
    affine A D + C x • affine B E = affine (A + x • B) (D + x • E) := by
  apply Matrix.ext
  intro i j
  simp only [affine,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
  ring

theorem evaluated_coeff (A B D E : Mat R) (x : R) (i : ℕ) :
    (affine (A + x • B) (D + x • E)).det.coeff i =
      atLine 4 (universal A B D E i) (some x) := by
  rw [← affine_substitute,← det_eval,expand_four (det_degree _ _)]
  simp only [← map_pow,coeff_add,coeff_C_mul,atLine,Finset.sum_range_succ,
    Finset.range_zero,Finset.sum_empty,universal]
  ring

end Specialization

section Grid
variable {K : Type*} [Field K]

theorem sample (A B D E : Mat K) (x y : K) :
    (A + x • B + y • (D + x • E)).det = Minor.first (universal A B D E) y (some x) := by
  rw [← det_eval,expand_four (det_degree _ _)]
  simp only [evaluated_coeff,Minor.first]

/-- Reconcile the 25 specialized determinant checks with the integral
coefficient formulas. In this statement only a ring homomorphism into
the residue field is needed. -/
theorem grid_specialize {R : Type*} [CommRing R] (f : R →+* K)
    (A B D E : Mat R) {F : ℕ → ℕ → K} {s r : Finset K}
    (hs : s.card = 5) (hr : r.card = 5)
    (h : ∀ y ∈ s, ∀ x ∈ r,
      (f.mapMatrix A + x • f.mapMatrix B + y • (f.mapMatrix D + x • f.mapMatrix E)).det =
      Minor.first F y (some x))
    (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
    f (universal A B D E i j) = F i j := by
  rw [map_universal]
  apply grid_unique hs hr _ i j hi hj
  intro y hy x hx
  rw [← sample]
  exact h y hy x hx

end Grid
end SU8.Quartic

