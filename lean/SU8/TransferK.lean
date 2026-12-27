import SU8.Quartic
import SU8.FixedProxy
import SU8.Exclusion

/-! Transport of the actual quartic coefficients and both end-column
minors from a Gaussian-rational proxy to the fixed residue certificate. -/
noncomputable section
namespace SU8.TransferK
open Matrix Polynomial Finset SU8.Proxy SU8.FixedProxy SU8.Elimination
open scoped Matrix Matrix.L2OpNorm
set_option maxRecDepth 6000
set_option maxHeartbeats 550000

def idx : (Fin 4 ⊕ Fin 4) ≃ Fin 8 :=
  { (finSumFinEquiv (m:=4) (n:=4)) with
    toFun := Sum.elim AnchorK.l AnchorK.h
    left_inv := by
      have e : Sum.elim AnchorK.l AnchorK.h = (finSumFinEquiv (m:=4) (n:=4)).toFun := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => apply Fin.ext; change i.val + 4 = 4 + i.val; omega
      rw [e]; exact finSumFinEquiv.left_inv
    right_inv := by
      have e : Sum.elim AnchorK.l AnchorK.h = (finSumFinEquiv (m:=4) (n:=4)).toFun := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => apply Fin.ext; change i.val + 4 = 4 + i.val; omega
      rw [e]; exact finSumFinEquiv.right_inv }

def blocks {R : Type} (V : Mat R 7) := V.submatrix idx idx

theorem unitary {V : M 7} (h : good V) : Fiber.Un (blocks V) := by
  unfold Fiber.Un blocks
  rw [conjTranspose_submatrix,submatrix_mul_equiv,show Vᴴ*V = 1 from h,submatrix_one_equiv]

def raw {R : Type} [CommRing R] (V : Mat R 7) :=
  Quartic.universal (V.submatrix AnchorK.l AnchorK.l) (V.submatrix AnchorK.l AnchorK.h)
    (V.submatrix AnchorK.h AnchorK.l) (V.submatrix AnchorK.h AnchorK.h)

theorem raw_canonical (V : M 7) :
    raw V = Quartic.coefficients (blocks V) := rfl

theorem raw_map {R K : Type} [CommRing R] [CommRing K] (r : R →+* K) (V : Mat R 7) (i j : ℕ) :
    r (raw V i j) = raw (r.mapMatrix V) i j := by
  unfold raw
  rw [Quartic.map_universal]; rfl

theorem sample (V : Mat Residue.K 7) (x y : Residue.K) :
    (AnchorK.block V x y).det = Minor.first (raw V) y (some x) := by
  unfold raw
  rw [←Quartic.sample]
  congr 1

def finiteGrid (a : ℕ → ℕ → Residue.K) : SU8.Residue.Mat 5 :=
  Matrix.of fun i j => a i.val j.val

theorem peval_eq (a : ℕ → ℕ → Residue.K) (x y : Residue.K) :
    AnchorK.peval (finiteGrid a) x y = Minor.first a y (some x) := by
  rw [AnchorK.peval_sum]
  have q (i : Fin 5) :
      (∑ j, finiteGrid a i j * x^j.val) = atLine 4 (a i.val) (some x) := by
    rw [atLine,←Fin.sum_univ_eq_sum_range]
    rfl
  simp only [q,Minor.first]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Fin.val_zero,
    Fin.val_succ,pow_zero,one_mul,pow_one,add_zero]
  ring

/-- The untwisted anchor contributes the negative of each quartic
coefficient. The six-row minors are invariant under this sign. -/
theorem anchor_quartic : finiteGrid (fun i j => -raw X₀ i j) = AnchorK.coeffs := by
  apply AnchorK.unique_block_coefficients
  intro x y
  have h : AnchorK.block AnchorK.V x y = (247:Residue.K) • AnchorK.block X₀ x y := by
    ext i j
    simp only [AnchorK.block,AnchorK.V,X₀,of_apply,smul_apply,smul_eq_mul]
    ring
  rw [h,det_smul,Fintype.card_fin,show (247:Residue.K)^4 = -1 by decide,neg_one_mul,sample,peval_eq]
  have t (i : ℕ) :
      atLine 4 (fun j => -raw X₀ i j) (some x) = -atLine 4 (raw X₀ i) (some x) := by
    simp [atLine,Finset.sum_neg_distrib]
  simp only [Minor.first,t]
  ring

theorem anchor_entry (i j : Fin 5) :
    raw X₀ i.val j.val = -AnchorK.coeffs i j := by rw [←anchor_quartic]; simp [finiteGrid]

theorem minor_eq (z : Residue.K) (b : Bool) :
    Minor.minor (Minor.sumForm (raw X₀) (some z)) (Minor.diffForm (raw X₀) (some z)) b =
      -AnchorK.minor AnchorK.coeffs z b := by
  have t (j : Fin 5) (p : Bool) :
      (if p then Minor.sumForm (raw X₀) (some z) else Minor.diffForm (raw X₀) (some z)) j.val =
      -AnchorK.sd AnchorK.coeffs z p j := by
    cases p <;> simp only [Bool.false_eq_true,if_true,if_false,Minor.sumForm,Minor.diffForm,
      AnchorK.sd,
      show raw X₀ 0 j.val = -AnchorK.coeffs 0 j from anchor_entry 0 j,
      show raw X₀ 1 j.val = -AnchorK.coeffs 1 j from anchor_entry 1 j,
      show raw X₀ 2 j.val = -AnchorK.coeffs 2 j from anchor_entry 2 j,
      show raw X₀ 3 j.val = -AnchorK.coeffs 3 j from anchor_entry 3 j,
      show raw X₀ 4 j.val = -AnchorK.coeffs 4 j from anchor_entry 4 j] <;> ring
  ext i j
  let d := i.val%3
  let e := j.val + if b then 1 else 0
  have a : (if b then j.succ else j.castSucc).val = e := by cases b <;> rfl
  simp only [Minor.minor,Minor.rows,submatrix_apply,id_eq,of_apply,neg_apply,
    AnchorK.minor,Elimination.row,a]
  by_cases q : d ≤ e ∧ e - d < 5
  · rw [if_pos (show i.val%3 ≤ e ∧ e ≤ i.val%3 + 4 from by change d ≤ e ∧ e ≤ d + 4; omega),
      dif_pos q]
    simpa using t ⟨e-d,q.2⟩ (decide (i.val<3))
  · rw [if_neg (show ¬(i.val%3 ≤ e ∧ e ≤ i.val%3 + 4) from by change ¬(d ≤ e ∧ e ≤ d+4); omega),
      dif_neg q,neg_zero]

def aDet {k : Type} [Field k] (a : ℕ → ℕ → k) (b : Bool) := (Minor.table a b).det

theorem table_degree {k : Type} [Field k] (a : ℕ → ℕ → k) (b : Bool) :
    (aDet a b).natDegree ≤ 9 := by
  unfold aDet
  have h (i j : Fin 6) : (Minor.table a b i j).natDegree ≤ Minor.wt i := by
    simp only [Minor.table,of_apply,Elimination.row,Minor.wt]
    split_ifs <;> first | exact Minor.ps_deg _ _ | exact Minor.pd_deg _ _ | simp
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [←map_intCast (C : k →+* k[X])]
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => h (σ i) i)).trans
  rw [Equiv.sum_comp σ Minor.wt]
  decide

theorem table_eval (b : Bool) (z : Residue.K) :
    (aDet (raw X₀) b).eval z = (AnchorK.minor AnchorK.coeffs z b).det := by
  rw [←line_coeff (table_degree _ _),aDet,Minor.table_at,minor_eq,det_neg,Fintype.card_fin]
  norm_num


/-- The polynomial table before evaluation in the two fields. -/
def ps (f : ℕ → ℕ → S) (j : ℕ) : S[X] :=
  C (2*(f 0 j+f 4 j)+2*f 2 j) + C (f 3 j-f 1 j)*X^1 + C (f 0 j+f 4 j)*X^2

def pd (f : ℕ → ℕ → S) (j : ℕ) : S[X] :=
  C (f 1 j+f 3 j) + C (f 4 j-f 0 j)*X^1

def table (f : ℕ → ℕ → S) (b : Bool) : Matrix (Fin 6) (Fin 6) S[X] :=
  Matrix.of fun i j => Elimination.row 4 (if i.val < 3 then ps f else pd f)
    (i.val % 3) (if b then j.succ else j.castSucc).val

variable {K : Type} [Field K]

theorem map_table (φ : S →+* K) (f : ℕ → ℕ → S) (b : Bool) :
    (Polynomial.mapRingHom φ).mapMatrix (table f b) =
      Minor.table (fun i j => φ (f i j)) b := by
  apply Matrix.ext; intro i j
  change Polynomial.map φ (table f b i j) = _
  simp only [table,Minor.table,of_apply,Elimination.row]
  split_ifs <;> simp only [ps,pd,Minor.ps,Minor.pd,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_zero,Polynomial.map_sub,Polynomial.map_ofNat,map_add,map_mul,map_sub,map_ofNat]

theorem map_table_det (φ : S →+* K) (V : Mat S 7) (b : Bool) :
    (table (raw V) b).det.map φ = aDet (raw (φ.mapMatrix V)) b := by
  unfold aDet
  change Polynomial.mapRingHom φ _ = _
  rw [RingHom.map_det,map_table]
  simp only [raw_map]

open SU8.Residue.Code SU8.ResidueData
theorem M0l {p : Residue.K[X]} (d : p.natDegree ≤ 9)
    (h : ∀ z, p.eval z = (AnchorK.minor AnchorK.coeffs z true).det) :
    p = (L M0).value := AnchorK.minor_M0 _ d h

theorem M6l {p : Residue.K[X]} (d : p.natDegree ≤ 9)
    (h : ∀ z, p.eval z = (AnchorK.minor AnchorK.coeffs z false).det) :
    p = (L M6).value := AnchorK.minor_M6 _ d h

theorem coeff_eq_of_map {p : S[X]} {q : Residue.K[X]} (h : p.map low = q) :
    low ∘ p.coeff = q.coeff := by
  funext i; rw [←h,coeff_map]; rfl

theorem table_to {k : Type} [Field k] (φ : S →+* k) (V : Mat S 7)
    (A : Mat k 7) (h : φ.mapMatrix V = A) (b : Bool) :
    (table (raw V) b).det.map φ = aDet (raw A) b := by
  rw [← h,map_table_det]

theorem M0_image {V : Mat S 7} (l : low.mapMatrix V = X₀) :
    low ∘ (table (raw V) true).det.coeff = (L M0).value.coeff := by
  have e := table_to (k:=Residue.K) low V X₀ l true
  have g := table_eval true
  have d := table_degree (raw X₀) true
  have r := M0l d (fun z => g z)
  exact coeff_eq_of_map (e.trans r)

theorem M6_image {V : Mat S 7} (l : low.mapMatrix V = X₀) :
    low ∘ (table (raw V) false).det.coeff = (L M6).value.coeff := by
  have e := table_to (k:=Residue.K) low V X₀ l false
  have g := table_eval false
  have d := table_degree (raw X₀) false
  have r := M6l d (fun z => g z)
  exact coeff_eq_of_map (e.trans r)

def separated {k : Type} [Field k] (p q : k[X]) := (syl 9 9 p.coeff q.coeff).det ≠ 0

theorem via_rows {k : Type} [Field k] {d e : ℕ} {a b f g : ℕ → k} (ha : f=a) (hb : g=b)
    (h : (syl d e a b).det ≠ 0) : (syl d e f g).det ≠ 0 := by rwa [ha,hb]

theorem delta_of_separated {k : Type} [Field k] (f : ℕ → ℕ → k)
    (h : separated (aDet f true) (aDet f false)) :
    Exclusion.deltaK f ≠ 0 := by
  have roweq (b : Bool) : Exclusion.tableRows f b = (Minor.table f b).det.coeff := by
    unfold Exclusion.tableRows; rfl
  unfold Exclusion.deltaK
  unfold aDet at h
  exact via_rows (d:=9) (e:=9) (roweq true) (roweq false) h

def rowsNZ (k : Type) (r : CommRing k) (d e : ℕ) (a b : ℕ → k) : Prop :=
  letI : CommRing k := r
  (syl d e a b).det ≠ 0

theorem rows_eq {k : Type} (r s : CommRing k) (h : r = s) (d e : ℕ) (a b : ℕ → k) :
    rowsNZ k r d e a b → rowsNZ k s d e a b := by rw [h]; exact id

theorem pass_separated {p q : S[X]} (h : passes 9 9 p.coeff q.coeff) :
    separated (p.map high) (q.map high) := by
  have t : rowsNZ ℂ Complex.commRing 9 9 (p.map high).coeff (q.map high).coeff := transfer_poly h
  exact rows_eq Complex.commRing (@EuclideanDomain.toCommRing ℂ
    (@Field.toEuclideanDomain ℂ Complex.instField)) rfl 9 9 _ _ t

theorem transport {V : Mat S 7} (l : low.mapMatrix V = X₀) :
    separated (aDet (raw (high.mapMatrix V)) true)
      (aDet (raw (high.mapMatrix V)) false) := by
  rw [←map_table_det,←map_table_det]
  have k := testK (f:=(table (raw V) true).det.coeff) (g:=(table (raw V) false).det.coeff)
    (M0_image l) (M6_image l)
  exact pass_separated k

theorem deltaK_proxy {V : M 7} (m : Twin V X₀ Y₀) :
    Exclusion.deltaK (Quartic.coefficients (blocks V)) ≠ 0 := by
  have t := transport m.first_low
  rw [m.first_high,raw_canonical] at t
  exact delta_of_separated _ t

theorem represents (V : M 7) :
    Exclusion.Represents (blocks V) (Quartic.coefficients (blocks V)) := by
  intro t c d
  have h := Quartic.coefficient_forms (blocks V) t c d
  by_cases hc : c = 0
  · simp only [if_pos hc] at h
    simpa only [Exclusion.scale,Exclusion.line,if_pos hc] using h
  · simp only [if_neg hc] at h
    simpa only [Exclusion.scale,Exclusion.line,if_neg hc] using h

theorem regular_proxy {V : M 7} (m : Twin V X₀ Y₀) (g : good V) :
    Physical.Regular (blocks V) :=
  Exclusion.regular (unitary g) (represents V) (deltaK_proxy m)

/-- Simultaneous unconditional regularity of the first three tests at the
actual rounded proxy. This also excludes singular balanced compressions. -/
theorem three_tests (p : ℕ) (R U : M 7) (u : certified U)
    (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    ∃ s : Fin 8 → Bool,
      let B := chartG p X₀ Y₀ R s
      let V := correct (project (signs ℂ s) (roundMatrix p X₀ Y₀ R))
      regulated p V U X₀ Y₀ (numerG p s B) (denomG p B) ∧
      Nonempty (Twin V X₀ Y₀) ∧
      deltaT Complex.I (1/8) V (V.map (starRingEnd ℂ)) ≠ 0 ∧
      Exclusion.deltaK (Quartic.coefficients (blocks V)) ≠ 0 ∧
      validB (verticalE V (V.map (starRingEnd ℂ)) Complex.I (1/8))
        (verticalH V (V.map (starRingEnd ℂ)) Complex.I (1/8)) ∧
      Physical.Regular (blocks V) := by
  obtain ⟨s,r,⟨m⟩,t⟩ := full_proxy p R U u h
  exact ⟨s,r,⟨m⟩,t,deltaK_proxy m,deltaB_proxy m,regular_proxy m r.1.1⟩

end SU8.TransferK

