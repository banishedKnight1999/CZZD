import SU8.Proxy
import SU8.AnchorData
import SU8.AnchorInterp
import SU8.ResidueData
import SU8.Elimination

/-! Fixed charts and arithmetic transport of the four regularity tests. -/
noncomputable section
namespace SU8.FixedProxy
open SU8.Proxy Matrix Polynomial Finset
open SU8.Elimination
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

section Resultants
variable {k : Type} [Field k] {d e : ℕ}

def pack (a : Fin d → k) : k[X] := ∑ i, C (a i) * X ^ i.val

theorem pack_coeff (a : Fin d → k) (j : Fin d) : (pack a).coeff j.val = a j := by
  simp [pack,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]

theorem pack_zero {a : Fin d → k} (z : pack a = 0) : a = 0 := by
  ext i; rw [←pack_coeff a i,z,coeff_zero]; rfl

theorem pack_lt {a : Fin d → k} (z : pack a ≠ 0) : (pack a).natDegree < d := by
  by_contra! h
  apply leadingCoeff_ne_zero.mpr z
  unfold leadingCoeff
  rw [pack,finset_sum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow,if_neg]
  change (pack a).natDegree ≠ i.val
  omega

theorem pack_product (a : Fin e → k) (P : k[X]) (deg : P.natDegree ≤ d) (j : ℕ) :
    (pack a * P).coeff j = ∑ i, a i * row d P.coeff i.val j := by
  rw [pack,Finset.sum_mul,finset_sum_coeff]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',Elimination.row]
  split_ifs <;> first | rfl | omega |
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j - i.val by omega)]

theorem syl_annihilator {P Q : k[X]} (p : P.natDegree ≤ d) (q : Q.natDegree ≤ e)
    (v : Fin (e+d) → k) (h : v ᵥ* syl d e P.coeff Q.coeff = 0) :
    pack (fun i : Fin e => v (i.castAdd d)) * P +
    pack (fun i : Fin d => v (i.natAdd e)) * Q = 0 := by
  ext j
  rw [coeff_add,pack_product _ _ p,pack_product _ _ q,coeff_zero]
  by_cases hj : j < e+d
  · have b := congrFun h ⟨j,hj⟩
    change (∑ i, v i * syl d e P.coeff Q.coeff i ⟨j,hj⟩) = 0 at b
    rw [Fin.sum_univ_add] at b
    simpa [syl] using b
  · have a (i : Fin e) : row d P.coeff i.val j = 0 := if_neg (by omega)
    have b (i : Fin d) : row e Q.coeff i.val j = 0 := if_neg (by omega)
    simp [a,b]

/-- Coprimality with the specified degrees rules out projective rank loss.
This works for the order-75 determinant without expanding its 75! terms. -/
theorem syl_nonzero {P Q : k[X]} (p : P.natDegree = d) (q : Q.natDegree = e)
    (c : IsCoprime P Q) : (syl d e P.coeff Q.coeff).det ≠ 0 := by
  intro h
  obtain ⟨v,vn,vz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let a := fun i : Fin e => v (i.castAdd d)
  let b := fun i : Fin d => v (i.natAdd e)
  have r : pack a * P + pack b * Q = 0 := syl_annihilator p.le q.le v vz
  have l : Q ∣ pack a := c.symm.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_left r]; exact dvd_neg.mpr (dvd_mul_left _ _))
  have m : P ∣ pack b := c.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_right r]; exact dvd_neg.mpr (dvd_mul_left _ _))
  have z : pack a = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd l hn
    exact (not_lt.mpr (q ▸ this)) (pack_lt hn)
  have w : pack b = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd m hn
    exact (not_lt.mpr (p ▸ this)) (pack_lt hn)
  apply vn; funext i
  exact Fin.addCases (fun j => congrFun (pack_zero z) j) (fun j => congrFun (pack_zero w) j) i
end Resultants

/-- Pairs of characteristic-zero numbers and their legitimate reductions
at i = 469 form a subring. Conjugate inputs must be supplied separately. -/
def matched : Subring (ℂ × F) where
  carrier := {x | reduces x.1 x.2}
  one_mem' := ⟨1,1,by simp,by simp,by simp⟩
  zero_mem' := ⟨0,1,by simp,by simp,by simp⟩
  add_mem' := fun h k => reduces_add h k
  mul_mem' := fun h k => reduces_mul h k
  neg_mem' := by
    intro x h
    obtain ⟨u,v,p,h,k⟩ := h
    exact ⟨-u,v,p,by simp [h],by simp [k]⟩

abbrev S := ↥matched
def high : S →+* ℂ := (RingHom.fst _ _).comp matched.subtype
def low : S →+* F := (RingHom.snd _ _).comp matched.subtype

theorem transfer {x : S} (h : low x ≠ 0) : high x ≠ 0 :=
  reduces_nonzero x.property h

theorem map_syl {A B : Type} [CommRing A] [CommRing B]
    (r : A →+* B) (d e : ℕ) (f g : ℕ → A) :
    r (syl d e f g).det = (syl d e (r ∘ f) (r ∘ g)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change r (syl d e f g i j) = _
  simp only [syl,of_apply,Elimination.row,Function.comp_apply,apply_ite r,map_zero]

def passes (d e : ℕ) (f g : ℕ → S) : Prop :=
  (syl d e (high ∘ f) (high ∘ g)).det ≠ 0

theorem transfer_resultant {d e : ℕ} {P Q : F[X]} {f g : ℕ → S}
    (hf : low ∘ f = P.coeff) (hg : low ∘ g = Q.coeff)
    (p : P.natDegree = d) (q : Q.natDegree = e) (c : IsCoprime P Q) : passes d e f g := by
  unfold passes
  rw [←map_syl]
  apply transfer
  rw [map_syl,hf,hg]
  exact syl_nonzero p q c

open SU8.Residue.Code SU8.ResidueData in
theorem testK {f g : ℕ → S} (hf : low ∘ f = (L M0).value.coeff)
    (hg : low ∘ g = (L M6).value.coeff) : passes 9 9 f g :=
  transfer_resultant hf hg M0_profile.1 M6_profile.1 coprime_M0_M6

open SU8.Residue.Code SU8.ResidueData in
theorem testB {f g : ℕ → S} (hf : low ∘ f = (L be).value.coeff)
    (hg : low ∘ g = (L bh).value.coeff) : passes 6 12 f g :=
  transfer_resultant hf hg be_profile.1 bh_profile.1 coprime_be_bh

open SU8.Residue.Code SU8.ResidueData in
theorem testP {f g : ℕ → S} (hf : low ∘ f = (L Binf).value.coeff)
    (hg : low ∘ g = (L Zinf).value.coeff) : passes 3 72 f g :=
  transfer_resultant hf hg Binf_profile.1 Zinf_profile.1 coprime_Binf_Zinf


/-- The twin matrices package the actual proxy and its conjugate with
both finite-field reductions. No conjugation is attempted in F_1009. -/
structure Twin (V : M 7) (A B : Mat F 7) where
  first : Mat S 7
  second : Mat S 7
  first_high : high.mapMatrix first = V
  second_high : high.mapMatrix second = V.map conj
  first_low : low.mapMatrix first = A
  second_low : low.mapMatrix second = B

theorem twin_exists {V : M 7} {A B : Mat F 7} {N : Mat G 7} {d : ℤ}
    (z : emb.mapMatrix N = (d:ℂ) • V) (h : (d:F) ≠ 0)
    (x : plus.mapMatrix N = (d:F) • A) (y : minus.mapMatrix N = (d:F) • B) :
    Nonempty (Twin V A B) := by
  have a := reduces_entries z h x y
  exact ⟨⟨Matrix.of (fun i j => ⟨(V i j,A i j),(a i j).1⟩),
    Matrix.of (fun i j => ⟨(conj (V i j),B i j),(a i j).2⟩),rfl,rfl,rfl,rfl⟩⟩

def imag : S :=
  ⟨(Complex.I,469),⟨⟨0,1⟩,1,by simp,by
    change ((⟨0,1⟩:G):ℂ) = emb 1 * Complex.I
    rw [GaussianInt.toComplex_def',map_one]; simp,by
    change plus ⟨0,1⟩ = plus 1 * 469
    rw [map_one,one_mul]
    change ((0:ℤ):F) + ((1:ℤ):F)*469 = 469
    simp⟩⟩

def eighth : S :=
  ⟨(1/8,883),⟨1,8,by rw [map_ofNat]; decide,by
    change emb 1 = emb 8 * (1/8)
    rw [map_one,map_ofNat]; norm_num,by
    change plus 1 = plus 8 * 883
    rw [map_one,map_ofNat]; decide⟩⟩

/-- The nonzero column in the Pauli row indexed by r, with spectator
indices left intact. Axes 0,1,2 are X,Y,Z. -/
def flip (axis : Fin 3) (r : Fin 8) : Fin 8 :=
  if axis = 2 then r else r + 4

def entry {k : Type} [CommRing k] (ii : k) (axis : Fin 3) (r : Fin 8) : k :=
  if axis = 0 then 1 else
  (if r.val < 4 then 1 else -1) * (if axis = 1 then -ii else 1)

/-- Entrywise contraction of tr(σ_j V σ_i V†)/8.
The factor entry(-i) is the conjugate of the output row coefficient. -/
def transferEntry {k : Type} [CommRing k] (ii weight : k) (V W : Mat k 7) (i j : Fin 3) : k :=
  weight * ∑ r, ∑ c,
    entry (-ii) j r * V r c * entry ii i c * W (flip j r) (flip i c)

def deltaT {k : Type} [CommRing k] (ii weight : k) (V W : Mat k 7) :=
  let t := transferEntry ii weight V W
  t 0 0 * t 2 2 - t 0 2 * t 2 0

theorem map_T {k l : Type} [CommRing k] [CommRing l] (f : k →+* l)
    (ii weight : k) (V W : Mat k 7) (i j : Fin 3) :
    f (transferEntry ii weight V W i j) =
    transferEntry (f ii) (f weight) (f.mapMatrix V) (f.mapMatrix W) i j := by
  simp only [transferEntry,entry,map_mul,map_sum,map_neg,apply_ite f,map_one,
    RingHom.mapMatrix_apply,map_apply]

theorem map_deltaT {k l : Type} [CommRing k] [CommRing l] (f : k →+* l)
    (ii weight : k) (V W : Mat k 7) :
    f (deltaT ii weight V W) =
    deltaT (f ii) (f weight) (f.mapMatrix V) (f.mapMatrix W) := by
  simp only [deltaT,map_sub,map_mul,map_T]

theorem testT {V : M 7} {A B : Mat F 7} (m : Twin V A B)
    (t : deltaT 469 883 A B = 278) :
    deltaT Complex.I (1/8) V (V.map conj) ≠ 0 := by
  have l : low (deltaT imag eighth m.first m.second) ≠ 0 := by
    rw [map_deltaT,m.first_low,m.second_low,show low imag=469 by rfl,show low eighth=883 by rfl,t]
    decide
  have p := transfer l
  rw [map_deltaT,m.first_high,m.second_high] at p
  exact p

/-- Generic determinant transport also applies to chart minors formed
over a polynomial ring, with no degree hypotheses on the coefficients. -/
theorem map_poly_det {k l : Type} [CommRing k] [CommRing l] (f : k →+* l)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) k[X]) (j : ℕ) :
    f (A.det.coeff j) = ((Polynomial.mapRingHom f).mapMatrix A).det.coeff j := by
  rw [← RingHom.map_det]
  exact (coeff_map f j).symm


abbrev X₀ := SU8.AnchorData.X
abbrev Y₀ := SU8.AnchorData.Y
theorem T00 : transferEntry (469:F) 883 X₀ Y₀ 0 0 = 418 := by decide +kernel
theorem T01 : transferEntry (469:F) 883 X₀ Y₀ 0 1 = 265 := by decide +kernel
theorem T02 : transferEntry (469:F) 883 X₀ Y₀ 0 2 = 199 := by decide +kernel
theorem T10 : transferEntry (469:F) 883 X₀ Y₀ 1 0 = 607 := by decide +kernel
theorem T11 : transferEntry (469:F) 883 X₀ Y₀ 1 1 = 281 := by decide +kernel
theorem T12 : transferEntry (469:F) 883 X₀ Y₀ 1 2 = 798 := by decide +kernel
theorem T20 : transferEntry (469:F) 883 X₀ Y₀ 2 0 = 820 := by decide +kernel
theorem T21 : transferEntry (469:F) 883 X₀ Y₀ 2 1 = 410 := by decide +kernel
theorem T22 : transferEntry (469:F) 883 X₀ Y₀ 2 2 = 0 := by decide +kernel

theorem deltaT_anchor : deltaT 469 883 X₀ Y₀ = 278 := by
  simp only [deltaT,T00,T22,T02,T20]; decide +kernel


def certified {n : ℕ} (V : M n) := good V ∧ V.det = 1

def regulated {n : ℕ} (p : ℕ) (V U : M n) (A B : Mat F n) (N : Mat G n) (d : ℤ) :=
  certified V ∧ frobenius (V-U) < Budget.eta p / 4096 ∧
  0 < d ∧ (d:ℝ) < 2^(32*p+1792) ∧ emb.mapMatrix N = (d:ℂ) • V ∧
  (∀ i j, |(N i j).re| ≤ d ∧ |(N i j).im| ≤ d) ∧
  (d:F) ≠ 0 ∧ plus.mapMatrix N = (d:F) • A ∧ minus.mapMatrix N = (d:F) • B

structure Presented {m : ℕ} (A B : SU8.Residue.Mat m) : Prop where
  xy : Bᵀ*A = 1
  dx : A.det = 1
  dy : B.det = 1
  prod : Anchor.charts A = 553

theorem anchor_ready : Presented AnchorData.X AnchorData.Y :=
  ⟨AnchorData.xy,AnchorData.dx,AnchorData.dy,AnchorData.prod⟩

theorem package {n : ℕ} (p : ℕ) (A B : Mat F n) (R U : M n) (hn : n = 7)
    (u : certified U) (h : ‖R-U‖ ≤ 1 / 2^(p+37)) (v : Presented A B) :
    ∃ s : Fin (n+1) → Bool,
      let C := chartG p A B R s
      let V := correct (project (signs ℂ s) (roundMatrix p A B R))
      regulated p V U A B (numerG p s C) (denomG p C) := by
  obtain ⟨s,a,b,c⟩ := rational_proxy p A B R U hn u.1 u.2 h v.xy v.dx v.dy (Anchor.as_prod A v.prod)
  exact ⟨s,⟨a,b⟩,c⟩

theorem full_proxy (p : ℕ) (R U : M 7) (u : certified U)
    (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    ∃ s : Fin 8 → Bool,
      let B := chartG p X₀ Y₀ R s
      let V := correct (project (signs ℂ s) (roundMatrix p X₀ Y₀ R))
      regulated p V U X₀ Y₀ (numerG p s B) (denomG p B) ∧
      Nonempty (Twin V X₀ Y₀) ∧ deltaT Complex.I (1/8) V (V.map conj) ≠ 0 := by
  obtain ⟨s,b⟩ := package (n:=7) p X₀ Y₀ R U rfl u h anchor_ready
  refine ⟨s,b,?_⟩
  obtain ⟨_,_,_,_,z,_,k,x,y⟩ := b
  obtain ⟨m⟩ := twin_exists z k x y
  exact ⟨⟨m⟩,testT m deltaT_anchor⟩


open SU8.Residue.Code SU8.ResidueData

def lower (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
def upper (i : Fin 4) : Fin 8 := ⟨i.val+4,by omega⟩
variable {k : Type} [CommRing k]

def block (V : Mat k 7) (y : k) (i j : Fin 4) :=
  V (lower i) (lower j) + y * V (upper i) (lower j)
def block' (V : Mat k 7) (y : k) (i j : Fin 4) :=
  V (lower i) (upper j) + y * V (upper i) (upper j)

def compressed (V W : Mat k 7) (ii y a b c : k) (i j : Fin 4) : k :=
  ∑ t, ((c * block V y i t + (a+ii*b)*block' V y i t) * block W y j t +
    ((a-ii*b)*block V y i t - c * block' V y i t) * block' W y j t)

def trcube (H : Fin 4 → Fin 4 → k) : k :=
  ∑ i, ∑ j, ∑ t, H i j * H j t * H t i

def sample (V W : Mat k 7) (ii y a b c : k) :=
  trcube (compressed V W ii y a b c)

def beF (j : ℕ) := sample X₀ Y₀ (469:F) j 481 731 881
def bhF (j : ℕ) := sample X₀ Y₀ (469:F) j (2*j*820) 0 (-(2*j*418+(1-(j:F)^2)*199))

theorem be_grid (i : Fin 7) : beF i.val = (L be).value.eval (i.val:F) := by
  rw [AnchorK.at_nat]
  fin_cases i <;> decide +kernel

theorem bh_grid (i : Fin 13) : bhF i.val = (L bh).value.eval (i.val:F) := by
  rw [AnchorK.at_nat]
  fin_cases i <;> decide +kernel


set_option maxHeartbeats 240000
theorem map_sample {l : Type} [CommRing l] (f : k →+* l)
    (V W : Mat k 7) (ii y a b c : k) :
    f (sample V W ii y a b c) =
      sample (f.mapMatrix V) (f.mapMatrix W) (f ii) (f y) (f a) (f b) (f c) := by
  simp only [sample,trcube,compressed,block,block',RingHom.mapMatrix_apply,map_apply,
    map_sum,map_mul,map_add,map_sub]

theorem sample_degree (V W : Mat F 7) (ii : F) {a b c : F[X]}
    {m : ℕ} (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) :
    (sample (C.mapMatrix V) (C.mapMatrix W) (C ii) X a b c).natDegree ≤
    (m+1+1)+(m+1+1)+(m+1+1) := by
  have e (A : Mat F 7) (i j : Fin 4) : (block (C.mapMatrix A) X i j).natDegree ≤ 1 := by
    unfold block
    apply natDegree_add_le_of_degree_le
    · change (C _ : F[X]).natDegree ≤ 1; simp
    · apply natDegree_mul_le.trans; simp [RingHom.mapMatrix_apply]
  have f (A : Mat F 7) (i j : Fin 4) : (block' (C.mapMatrix A) X i j).natDegree ≤ 1 := by
    unfold block'
    apply natDegree_add_le_of_degree_le
    · change (C _ : F[X]).natDegree ≤ 1; simp
    · apply natDegree_mul_le.trans; simp [RingHom.mapMatrix_apply]
  have ab : (a+C ii*b).natDegree ≤ m :=
    natDegree_add_le_of_degree_le ha ((natDegree_C_mul_le _ _).trans hb)
  have ba : (a-C ii*b).natDegree ≤ m :=
    (natDegree_sub_le_of_le ha ((natDegree_C_mul_le _ _).trans hb)).trans (le_of_eq (max_self _))
  have h (i j) :
      (compressed (C.mapMatrix V) (C.mapMatrix W) (C ii) X a b c i j).natDegree ≤ m+1+1 := by
    apply natDegree_sum_le_of_forall_le; intro t _
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le_of_le
        (natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hc (e V i t))
          (natDegree_mul_le_of_le ab (f V i t))) (e W j t)
    · exact natDegree_mul_le_of_le
        ((natDegree_sub_le_of_le (natDegree_mul_le_of_le ba (e V i t))
          (natDegree_mul_le_of_le hc (f V i t))).trans (le_of_eq (max_self _))) (f W j t)
  unfold sample trcube
  apply natDegree_sum_le_of_forall_le; intro i _
  apply natDegree_sum_le_of_forall_le; intro j _
  apply natDegree_sum_le_of_forall_le; intro t _
  exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (h i j) (h j t)) (h t i)

def verticalE (V W : Mat k 7) (ii weight : k) : k[X] :=
  let t := transferEntry ii weight V W
  sample (C.mapMatrix V) (C.mapMatrix W) (C ii) X
    (C (t 1 0*t 2 2 - t 2 0*t 1 2))
    (C (t 2 0*t 0 2 - t 0 0*t 2 2))
    (C (t 0 0*t 1 2 - t 1 0*t 0 2))

def verticalH (V W : Mat k 7) (ii weight : k) : k[X] :=
  let t := transferEntry ii weight V W
  sample (C.mapMatrix V) (C.mapMatrix W) (C ii) X
    (2*X*C (t 2 0) + (1-X^2)*C (t 2 2)) 0
    (-(2*X*C (t 0 0)+(1-X^2)*C (t 0 2)))

theorem map_poly_C {l : Type} [CommRing l] (f : k →+* l) (V : Mat k 7) :
    (Polynomial.mapRingHom f).mapMatrix (C.mapMatrix V) = C.mapMatrix (f.mapMatrix V) := by
  apply Matrix.ext; intro i j; change (C (V i j)).map f = C (f (V i j)); rw [Polynomial.map_C]

theorem map_vertical {l : Type} [CommRing l] (f : k →+* l)
    (V W : Mat k 7) (ii weight : k) :
    (verticalE V W ii weight).map f = verticalE (f.mapMatrix V) (f.mapMatrix W) (f ii) (f weight) ∧
    (verticalH V W ii weight).map f = verticalH (f.mapMatrix V) (f.mapMatrix W) (f ii) (f weight) := by
  have e (z : k) : Polynomial.mapRingHom f (C z) = C (f z) := Polynomial.map_C _
  have x : Polynomial.mapRingHom f X = X := Polynomial.map_X _
  change Polynomial.mapRingHom f _ = _ ∧ Polynomial.mapRingHom f _ = _
  simp only [verticalE,verticalH,map_sample,map_poly_C,e,x,map_pow,map_add,map_mul,map_ofNat,
    map_zero,map_one,map_neg,map_sub,map_T,and_self]

theorem eval_C_mat (z : F) (A : Mat F 7) :
    (evalRingHom z).mapMatrix (C.mapMatrix A) = A := by
  ext i j; exact eval_C

theorem verticalE_anchor : verticalE X₀ Y₀ 469 883 = (L be).value := by
  apply AnchorK.grid_unique (n:=7) (by decide) _ _ _ (by rw [be_profile.1]; decide)
  · intro i
    change evalRingHom (i.val:F) _ = _
    simp only [verticalE,map_sample,eval_C_mat,coe_evalRingHom,eval_C,eval_X,
      T10,T22,T20,T12,T02,T00]
    rw [show (607:F)*0-820*798=481 by decide,show (820:F)*199-418*0=731 by decide,
      show (418:F)*798-607*199=881 by decide]
    exact be_grid i
  · apply Nat.lt_succ_of_le
    exact sample_degree (m:=0) _ _ _ (by rw [natDegree_C]) (by rw [natDegree_C]) (by rw [natDegree_C])

theorem verticalH_anchor : verticalH X₀ Y₀ 469 883 = (L bh).value := by
  apply AnchorK.grid_unique (n:=13) (by decide) _ _ _ (by rw [bh_profile.1]; decide)
  · intro i
    change evalRingHom (i.val:F) _ = _
    simp only [verticalH,map_sample,eval_C_mat,coe_evalRingHom,eval_C,eval_X,
      Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,
      T22,T20,T02,T00,mul_zero,add_zero]
    have hh := bh_grid i
    unfold bhF at hh
    exact hh
  · apply Nat.lt_succ_of_le
    have t (a b : F) : (2*X*C a+(1-X^2)*C b).natDegree ≤ 2 := by
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans; rw [natDegree_C,add_zero]; apply natDegree_mul_le.trans; simp
      · apply natDegree_mul_le.trans
        simp only [natDegree_C,add_zero]
        apply (natDegree_sub_le _ _).trans; simp
    exact sample_degree (m:=2) _ _ _ (t _ _) (by simp) (by rw [natDegree_neg]; apply t)


theorem transfer_poly {p q : S[X]} {d e : ℕ}
    (h : passes d e p.coeff q.coeff) :
    (syl d e (p.map high).coeff (q.map high).coeff).det ≠ 0 := by
  have a (v : S[X]) : (v.map high).coeff = high ∘ v.coeff := by
    funext i; exact coeff_map high i
  rw [a,a]; exact h

def validB (p q : ℂ[X]) := (syl 6 12 p.coeff q.coeff).det ≠ 0

theorem deltaB_proxy {V : M 7} (m : Twin V X₀ Y₀) :
    validB (verticalE V (V.map conj) Complex.I (1/8))
      (verticalH V (V.map conj) Complex.I (1/8)) := by
  have l := map_vertical low m.first m.second imag eighth
  rw [m.first_low,m.second_low,show low imag=469 by rfl,show low eighth=883 by rfl,
    verticalE_anchor,verticalH_anchor] at l
  have a := testB (f:=(verticalE m.first m.second imag eighth).coeff)
    (g:=(verticalH m.first m.second imag eighth).coeff)
    (by rw [←l.1]; funext j; exact (coeff_map low j).symm)
    (by rw [←l.2]; funext j; exact (coeff_map low j).symm)
  have b : validB ((verticalE m.first m.second imag eighth).map high) ((verticalH m.first m.second imag eighth).map high) := transfer_poly a
  have t := map_vertical high m.first m.second imag eighth
  rw [m.first_high,m.second_high] at t
  rw [t.1,t.2] at b
  exact b

end SU8.FixedProxy

