import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import SU8.Budget
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NoncommRing

/-! §5 — congruence-preserving Cayley construction. -/
open Matrix Finset
open scoped Matrix ComplexConjugate
noncomputable section
namespace SU8.Proxy

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) k
abbrev M (n : ℕ) := Mat ℂ n
variable {n : ℕ}
abbrev F := ZMod 1009
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
instance prime : Fact (Nat.Prime 1009) := ⟨by decide⟩

/-- The two images of i and the scalar twist in (5.3). -/
theorem constants :
    (469 : F)^2 = -1 ∧ (192 : F)*247 = 1 ∧ (192 : F)^4 = -1 ∧
    (192 : F)^8 = 1 ∧ (247 : F)^8 = 1 ∧ (192 : F)^432 = 1 ∧
    (278 : F) ≠ 0 ∧ (26 : F) ≠ 0 ∧ (994 : F) ≠ 0 ∧ (649 : F) ≠ 0 ∧ (553 : F) ≠ 0 := by
  decide

theorem split_residues (x y : F) :
    let a := (x+y)/2
    let b := (x-y)/(2*469)
    a + 469*b = x ∧ a - 469*b = y := by
  have h : (469:F) ≠ 0 := by decide
  have ht : (2:F) ≠ 0 := by decide
  dsimp
  constructor <;> field_simp <;> ring

section Cayley
variable {k : Type} [CommRing k]

/-- A ring identity with no complex inverse. In the split finite field
X' and Y' are the transposed matrices in the other residue factor. -/
theorem inverse_sum {X X' Y Y' : Mat k n}
    (h : X' * X = 1) (l : Y' * (1+X') = 1) (r : (1+X)*Y = 1) :
    Y' + Y = 1 := by
  have h₁ : Y'*X' = 1-Y' := by rw [mul_add,mul_one] at l; exact eq_sub_of_add_eq' l
  have h₂ : X*Y = 1-Y := by rw [add_mul,one_mul] at r; exact eq_sub_of_add_eq' r
  have h₃ : (1-Y') * (1-Y) = Y'*Y := by
    rw [← h₁,← h₂,mul_assoc,← mul_assoc X' X,h,one_mul]
  rw [sub_mul,one_mul,mul_sub,mul_one,sub_sub_eq_add_sub] at h₃
  have := sub_eq_zero.mpr h₃
  apply sub_eq_zero.mp
  calc
    _ = -((1 - Y + Y' * Y - Y') - Y' * Y) := by abel
    _ = 0 := by rw [this, neg_zero]

def lift (D W : Mat k n) := D * (W + W - 1)

/-- The rational inverse Cayley transform reduces to the original residue. -/
theorem lift_retract {D X X' Y Y' W : Mat k n}
    (d : D*D = 1) (h : X' * (D*X) = 1)
    (l : Y' * (1+X') = 1) (r : (1+D*X)*Y = 1)
    (w : (1 - (Y'-Y))*W = 1) : lift D W = X := by
  have y := inverse_sum h l r
  have e : 1 - (Y'-Y) = Y+Y := by calc
    _ = Y'+Y-(Y'-Y) := by rw [y]
    _ = _ := by abel
  rw [e, add_mul, ← mul_add] at w
  have a : W+W = 1+D*X := by
    calc
      _ = ((1+D*X)*Y)*(W+W) := by rw [r,one_mul]
      _ = _ := by rw [mul_assoc,w,mul_one]
  unfold lift
  rw [a,add_sub_cancel_left,← mul_assoc,d,one_mul]

def phase (z : k) : Mat k n := diagonal fun i => if i = Fin.last n then z else 1

theorem phase_det (z : k) : det (phase (n:=n) z) = z := by
  rw [phase,det_diagonal]
  simp

theorem phase_one : phase (n:=n) (1:k) = 1 := by simp [phase,diagonal_one]

theorem correction_mod {P Q X : Mat k n} (hx : P = X) (hq : Q.det = 1) :
    P * phase Q.det = X := by rw [hx,hq,phase_one,mul_one]

theorem map_phase {l : Type} [CommRing l] (f : k →+* l) (z : k) :
    (phase (n:=n) z).map f = phase (f z) := by
  ext i j
  simp [phase,diagonal_apply,apply_ite f]

theorem map_lift {l : Type} [CommRing l] (f : k →+* l) (D W : Mat k n) :
    (lift D W).map f = lift (D.map f) (W.map f) := by
  change f.mapMatrix (D*(W+W-1)) = _
  rw [map_mul,map_sub,map_add,map_one]
  rfl

end Cayley

def H (Y : M n) := Yᴴ - Y
def good (X : M n) := Xᴴ * X = 1

theorem skew (Y : M n) : (H Y)ᴴ = - H Y := by simp [H]

theorem good_mul {X Y : M n} (h : good X) (k : good Y) : good (X*Y) := by
  unfold good at *
  rw [conjTranspose_mul,← mul_assoc,mul_assoc Yᴴ,h,mul_one,k]

theorem lift_good {D Y W : M n} (d : good D) (w : (1-H Y)*W = 1) :
    good (lift D W) := by
  apply good_mul d
  have t := congrArg Matrix.conjTranspose w
  simp only [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,skew,sub_neg_eq_add] at t
  have e : Wᴴ + W = Wᴴ * W + Wᴴ * W := by
    calc
      _ = Wᴴ*((1-H Y)*W) + (Wᴴ*(1+H Y))*W := by rw [w,t,mul_one,one_mul]
      _ = _ := by noncomm_ring
  unfold good
  rw [conjTranspose_sub,conjTranspose_add,conjTranspose_one]
  calc
    _ = 1 + ((Wᴴ*W+Wᴴ*W) - (Wᴴ+W)) + ((Wᴴ*W+Wᴴ*W) - (Wᴴ+W)) := by noncomm_ring
    _ = 1 := by rw [e]; abel

def correct (P : M n) := P * phase (conj P.det)

theorem phase_good {z : ℂ} (e : conj z * z = 1) : good (phase (n:=n) (conj z)) := by
  unfold good phase
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  apply Eq.trans _ diagonal_one
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i = Fin.last n
  · simp [hi,Complex.star_def,mul_comm z,e]
  · simp [hi]

theorem det_good {P : M n} (h : good P) : conj P.det * P.det = 1 := by
  change star P.det * P.det = 1
  rw [← det_conjTranspose,← det_mul,show Pᴴ * P = 1 from h,det_one]

theorem correct_special {P : M n} (h : good P) :
    good (correct P) ∧ (correct P).det = 1 := by
  have z := det_good h
  unfold correct
  exact ⟨good_mul h (phase_good z), by rw [det_mul,phase_det,mul_comm,z]⟩

def congrRound (p : ℕ) (r : F) (x : ℝ) : ℤ :=
  let a := ((2:F)^(p+54)*r).val
  (a:ℤ) + 1009*Budget.nearest ((2^(p+54)*x-a)/1009)

theorem congrRound_mod (p : ℕ) (r : F) (x : ℝ) :
    (congrRound p r x : F) = (2:F)^(p+54)*r := by
  have z : (1009:F) = 0 := by decide
  simp [congrRound,z,ZMod.natCast_zmod_val]

theorem congrRound_error (p : ℕ) (r : F) (x : ℝ) :
    |(congrRound p r x : ℝ) / 2^(p+54) - x| ≤ 1 / (2 * Budget.grid p) := by
  let a := ((2:F)^(p+54)*r).val
  have h := abs_le.mp (Budget.nearest_error ((2^(p+54)*x-(a:ℝ))/1009))
  have e : (2:ℝ)^(p+54) = 1024 * Budget.grid p := by
    unfold Budget.grid
    rw [show p+54=p+44+10 by omega,pow_add]; ring
  have b := Budget.grid_pos p
  unfold congrRound
  dsimp only
  push_cast
  change |((a:ℝ) + 1009*(Budget.nearest ((2^(p+54)*x-(a:ℝ))/1009):ℝ)) / _ - x| ≤ _
  rw [e] at h ⊢
  rw [abs_le]
  have E : (1:ℝ)/(2*Budget.grid p) = 512/(1024 * Budget.grid p) := by field_simp; ring
  rw [E, ← neg_div,div_sub' (by positivity : (1024:ℝ)* Budget.grid p ≠ 0)]
  constructor <;> apply (div_le_div_iff_of_pos_right (by positivity : 0 < (1024:ℝ)* Budget.grid p)).2 <;> linarith

theorem denominator_budget (p : ℕ) :
    ((12:ℝ)*(2^(p+54))^2)^16 < 2^(32*p+1792) := by
  rw [mul_pow,←pow_mul,←pow_mul,show (p+54)*(2*16)=32*p+1728 by omega,
    show 32*p+1792=32*p+1728+64 by omega,pow_add (2:ℝ) (32*p+1728) 64,mul_comm ((12:ℝ)^16)]
  exact mul_lt_mul_of_pos_left (by norm_num : (12:ℝ)^16 < 2^64) (by positivity : 0 < (2:ℝ)^(32*p+1728))

def chart (C : M n) (s : Fin (n+1) → ℂ) := 1 + diagonal s * C

theorem step_det (C : M n) (s : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : s i = 0) (z : ℂ) :
    det (chart C (Function.update s i z)) = det (chart C s)
      + z * det ((chart C s).updateRow i (C i)) := by
  have eq : chart C (Function.update s i z) =
      (chart C s).updateRow i (chart C s i + z • C i) := by
    ext j k
    by_cases h : j = i
    · subst j
      rw [updateRow_self]
      simp [chart,diagonal_mul,hi]
    · rw [updateRow_ne h]
      simp [chart,diagonal_mul,h]
  rw [eq,det_updateRow_add,updateRow_eq_self,det_updateRow_smul]

theorem pick_sign (a b : ℂ) : ∃ z : ℂ, (z=1 ∨ z= -1) ∧ ‖a‖ ≤ ‖a+z*b‖ := by
  have t := norm_add_le (a+b) (a+(-1)*b)
  rw [show a+b+(a+(-1)*b) = (2:ℝ) • a by rw [two_smul]; ring, norm_smul] at t
  norm_num at t
  by_cases h : ‖a‖ ≤ ‖a+b‖
  · exact ⟨1, Or.inl rfl,by simpa using h⟩
  · exact ⟨-1, Or.inr rfl,by simp; linarith⟩

theorem partial_signs (C : M n) (S : Finset (Fin (n+1))) :
    ∃ s : Fin (n+1) → ℂ, 1 ≤ ‖det (chart C s)‖ ∧
      (∀ i ∈ S, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ S, s i = 0) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [chart,show diagonal (0 : Fin (n+1) → ℂ) = 0 from diagonal_zero],by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨s,hs,hs₁,hs₂⟩ := ih
    obtain ⟨z,hz,h⟩ := pick_sign (det (chart C s)) (det ((chart C s).updateRow i (C i)))
    refine ⟨Function.update s i z,?_,?_,?_⟩
    · rw [step_det C s i (hs₂ i hi)]; exact hs.trans h
    · intro j hj
      rcases mem_insert.mp hj with hj | hj
      · subst j; simpa using hz
      · simpa [show j ≠ i from fun e => hi (e ▸ hj)] using hs₁ j hj
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simpa [hj.1] using hs₂ j hj.2

theorem choose_signs (C : M n) :
    ∃ s : Fin (n+1) → ℂ, (∀ i, s i = 1 ∨ s i = -1) ∧
    good (diagonal s) ∧ diagonal s * diagonal s = 1 ∧ 1 ≤ ‖det (chart C s)‖ := by
  obtain ⟨s,hs,h,_⟩ := partial_signs C univ
  have v (i) := h i (mem_univ i)
  refine ⟨s,v,?_,?_,hs⟩
  · unfold good
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    apply Eq.trans _ diagonal_one
    apply congrArg Matrix.diagonal
    funext i
    rcases v i with a|a <;> simp [a]
  · rw [diagonal_mul_diagonal]
    apply Eq.trans _ diagonal_one
    apply congrArg Matrix.diagonal
    funext i
    rcases v i with a|a <;> simp [a]


open scoped Matrix.L2OpNorm ComplexOrder

theorem norm_good {V : M n} (h : good V) : ‖V‖ = 1 := by
  have e := l2_opNorm_conjTranspose_mul_self V
  rw [show Vᴴ * V = 1 from h,norm_one] at e
  nlinarith [norm_nonneg V]

theorem cayley_exists (Y : M n) : IsUnit (1-H Y) := by
  have h : (1-H Y)ᴴ * (1-H Y) = 1 + (H Y)ᴴ * H Y := by
    rw [conjTranspose_sub,conjTranspose_one,skew]; noncomm_ring
  have b : IsUnit ((1-H Y)ᴴ * (1-H Y)) := by
    rw [h]; exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self (H Y))).isUnit
  rw [isUnit_iff_isUnit_det,det_mul] at b
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right b)

theorem cayley_contracts {Y W : M n} (h : (1-H Y)*W = 1) : ‖W‖ ≤ 1 := by
  have e : ‖W+W-1‖ = 1 := by
    have g : good (1 : M n) := by simp [good]
    simpa [lift] using norm_good (lift_good g h)
  have k := norm_add_le (W+W-1) (1:M n)
  rw [sub_add_cancel,e,norm_one,← two_smul ℝ W,norm_smul] at k
  norm_num at k; linarith

theorem root_iff (A : M n) (z : ℂ) : z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero,Polynomial.IsRoot.def,
    Matrix.charpoly,eval_det,matPolyEquiv_charmatrix,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,spectrum.mem_iff,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,not_ne_iff]
  rfl

theorem card_roots (A : M n) : A.charpoly.roots.card = n+1 := by
  have e := Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly)
  simpa [Matrix.charpoly_natDegree_eq_dim] using e.symm

theorem prod_bound {R : ℝ} (hR : 0 ≤ R) (t : Multiset ℂ)
    (h : ∀ z ∈ t, ‖z‖ ≤ R) : ‖t.prod‖ ≤ R^t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (h z (by simp)) (ih (fun x hx => h x (by simp [hx]))) (norm_nonneg _) hR

theorem det_bound (A : M n) : ‖A.det‖ ≤ ‖A‖^(n+1) := by
  rw [det_eq_prod_roots_charpoly]
  have h := prod_bound (norm_nonneg A) A.charpoly.roots fun z hz =>
    spectrum.norm_le_norm_of_mem ((root_iff _ _).mp hz)
  rwa [card_roots] at h

/-- Bound a determinant by isolating the root corresponding to the
maximal-modulus spectral value of the inverse Gram matrix. -/
theorem root_det_bound (A : M n) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ‖A.det‖ ≤ ‖z‖ * ‖A‖^n := by
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((root_iff _ _).mpr hz)
  have hc := card_roots A
  rw [hs, Multiset.card_cons] at hc
  rw [det_eq_prod_roots_charpoly,hs,Multiset.prod_cons,norm_mul]
  have e : ‖A‖^n = ‖A‖^s.card := congrArg (fun k : ℕ => ‖A‖^k) (Nat.succ.inj hc).symm
  rw [e]
  refine mul_le_mul_of_nonneg_left (prod_bound (norm_nonneg _) _ ?_) (norm_nonneg _)
  intro x hx
  apply spectrum.norm_le_norm_of_mem
  rw [← root_iff,hs]
  simp [hx]

theorem chart_bound {A B : M n} (h : A*B = 1) (d : 1 ≤ ‖A.det‖) : ‖B‖ ≤ ‖A‖^n := by
  letI : CStarAlgebra (M n) := {}
  let V : (M n)ˣ := ⟨Bᴴ*B,A*Aᴴ,by
    rw [mul_assoc,←mul_assoc B,Matrix.mul_eq_one_comm.mp h,one_mul,
      ←conjTranspose_mul,h,conjTranspose_one],by
    rw [mul_assoc,←mul_assoc Aᴴ,←conjTranspose_mul,Matrix.mul_eq_one_comm.mp h,
      conjTranspose_one,one_mul,h]⟩
  obtain ⟨z,hz,hv⟩ := spectrum.exists_nnnorm_eq_spectralRadius (V : M n)
  have e : ‖z‖ = ‖B‖ * ‖B‖ := by
    have e' := congrArg ENNReal.toReal hv
    have st : IsSelfAdjoint (V : M n) := IsSelfAdjoint.star_mul_self B
    rw [st.toReal_spectralRadius_complex_eq_norm] at e'
    change _ = ‖Bᴴ * B‖ at e'
    simpa [l2_opNorm_conjTranspose_mul_self] using e'
  have e' : z⁻¹ ∈ spectrum ℂ (A * Aᴴ) :=
    (spectrum.inv₀_mem_inv_iff (a:=V)).mpr hz
  have b := root_det_bound _ e'
  rw [det_mul,det_conjTranspose,norm_mul,norm_star,norm_inv] at b
  have v : 1 ≤ ‖A.det‖ * ‖A.det‖ := one_le_mul_of_one_le_of_one_le d d
  have l : ‖A * Aᴴ‖ ≤ ‖A‖ * ‖A‖ := by simpa [l2_opNorm_conjTranspose] using norm_mul_le A Aᴴ
  have aux := v.trans (b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) l n) (by positivity)))
  rw [e,mul_pow] at aux
  have bn : 0 < ‖B‖ := norm_pos_iff.mpr (fun b => by simp [b] at h)
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul] at aux
  nlinarith [pow_nonneg (norm_nonneg A) n]


/-- Resolvent perturbation, including existence at the perturbed argument. -/
theorem perturb {A E Y : M n} (h : A*Y = 1) (hy : ‖Y‖ ≤ 256) (he : ‖E‖ < 1/512) :
    IsUnit (A-E) ∧ ‖(A-E)⁻¹‖ < 512 := by
  have t : ‖Y*E‖ < 1/2 := (norm_mul_le _ _).trans_lt <|
    (mul_le_mul_of_nonneg_right hy (norm_nonneg E)).trans_lt (by linarith)
  have u : IsUnit (A-E) := by
    have e : A-E = A*(1-Y*E) := by rw [mul_sub,mul_one,←mul_assoc,h,one_mul]
    rw [e]
    exact (Matrix.isUnit_of_left_inverse (Matrix.mul_eq_one_comm.mp h)).mul
      (isUnit_one_sub_of_norm_lt_one (by linarith))
  refine ⟨u,?_⟩
  let Z := (A-E)⁻¹
  have z : (A-E)*Z = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)
  have eq : Z = Y+(Y*E)*Z := by
    calc
      _ = Y*((A-E)*Z)+(Y*E)*Z := by
        rw [←mul_assoc,mul_sub,Matrix.mul_eq_one_comm.mp h,sub_mul,one_mul,sub_add_cancel]
      _ = _ := by rw [z,mul_one]
  have a := norm_add_le Y (Y*E*Z)
  rw [←eq] at a
  have b := (norm_mul_le (Y*E) Z).trans (mul_le_mul_of_nonneg_right t.le (norm_nonneg Z))
  change ‖Z‖ < 512
  by_contra! f
  have b' := (norm_mul_le (Y*E) Z).trans_lt (mul_lt_mul_of_pos_right t (by linarith : 0 < ‖Z‖))
  linarith

/-- Direct cancellation at the exact unitary avoids the second inverse in the
error estimate. This saves a factor of 1024 in the printed bound. -/
theorem cayley_error {V E Y W : M n} (v : good V) (y : (1+V+E)*Y=1)
    (w : (1-H Y)*W=1) :
    ‖(W+W-1)-V‖ ≤ 2 * ‖Y‖ * ‖E‖ := by
  have a := Matrix.mul_eq_one_comm.mp y
  have b := congrArg Matrix.conjTranspose y
  simp only [conjTranspose_mul,conjTranspose_add,conjTranspose_one] at b
  have l : Y*(1+V) = 1-Y*E := by rw [mul_add] at a; exact eq_sub_of_add_eq a
  have r : Yᴴ*(1+V) = V-Yᴴ*Eᴴ*V := by
    rw [mul_add] at b
    have t : Yᴴ*(1+Vᴴ) = 1-Yᴴ*Eᴴ := eq_sub_of_add_eq b
    have q := congrArg (fun X : M n => X*V) t
    dsimp only at q
    rw [mul_assoc,add_mul,one_mul,show Vᴴ*V=1 from v,sub_mul,one_mul,add_comm V] at q
    exact q
  have eq : (W+W-1)-V = W*(Y*E - Yᴴ*Eᴴ*V) := by
    calc
      _ = W*(1+1)- W*(1-H Y)*(1+V) := by rw [Matrix.mul_eq_one_comm.mp w]; noncomm_ring
      _ = W*((1+1) - ((1+V) - (Yᴴ*(1+V) - Y*(1+V)))) := by unfold H; noncomm_ring
      _ = _ := by rw [l,r]; noncomm_ring
  rw [eq]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (cayley_contracts w) (norm_nonneg _)).trans
  rw [one_mul]
  apply (norm_sub_le _ _).trans
  have j := norm_mul_le (Yᴴ*Eᴴ) V
  rw [norm_good v,mul_one] at j
  have k := norm_mul_le Yᴴ Eᴴ
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose] at k
  linarith [norm_mul_le Y E]

theorem left_contraction {D : M n} (d : good D) (X : M n) : ‖D*X‖ ≤ ‖X‖ := by
  simpa [norm_good d] using norm_mul_le D X

theorem determinant_variation (s : Multiset ℂ) {r : ℝ}
    (h : ∀ z ∈ s, ‖z‖ ≤ 1 ∧ ‖z-1‖ ≤ r) :
    ‖s.prod-1‖ ≤ (s.card:ℝ)*r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z t ih =>
    obtain ⟨a,b⟩ := h z (by simp)
    have c := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.prod_cons,Multiset.card_cons,show z*t.prod-1 = z*(t.prod-1)+(z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_right a (norm_nonneg (t.prod-1))]

theorem det_error {U P : M n} (u : good U) (p : good P) (d : det U = 1) :
    ‖P.det-1‖ ≤ (n+1:ℝ) * ‖P-U‖ := by
  let A := Uᴴ*P
  have g : good Uᴴ := by
    unfold good; rw [conjTranspose_conjTranspose]; exact Matrix.mul_eq_one_comm.mp u
  have v : good A := good_mul g p
  have da : det A = det P := by simp [A,det_mul,det_conjTranspose,d]
  have e : ‖A-1‖ ≤ ‖P-U‖ := by
    simpa [A,mul_sub,show Uᴴ * U = 1 from u] using left_contraction g (P-U)
  have h (z) (hz : z ∈ A.charpoly.roots) : ‖z‖ ≤ 1 ∧ ‖z-1‖ ≤ ‖P-U‖ := by
    have t := (root_iff _ _).mp hz
    refine ⟨(spectrum.norm_le_norm_of_mem t).trans (norm_good v).le,?_⟩
    have b : z-1 ∈ spectrum ℂ (A-1) := by
      rw [sub_eq_add_neg,add_comm A,← map_one (algebraMap ℂ (M n)),← spectrum.add_mem_iff]
      rwa [sub_add_cancel]
    exact (spectrum.norm_le_norm_of_mem b).trans e
  have bound := determinant_variation _ h
  rw [card_roots,← det_eq_prod_roots_charpoly,da] at bound
  simpa using bound

/-- The phase correction is controlled by a rank-one orthogonal projection. -/
theorem phase_error (z : ℂ) : ‖phase (n:=n) z - 1‖ ≤ ‖z-1‖ := by
  let E : M n := diagonal fun i => if i = Fin.last n then 1 else 0
  have v : Eᴴ * E = E := by
    unfold E; rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hi : i = Fin.last n <;> simp [hi]
  have t := l2_opNorm_conjTranspose_mul_self E
  rw [v] at t
  have h : ‖E‖ ≤ 1 := by nlinarith
  have b : phase z - 1 = (z-1) • E := by
    ext i j
    simp only [E,phase,sub_apply,smul_apply,smul_eq_mul,diagonal_apply,one_apply]
    split_ifs <;> simp
  rw [b,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem correct_error {U P : M n} (u : good U) (p : good P) (d : det U = 1) :
    ‖correct P - U‖ ≤ (n+2:ℝ)*‖P-U‖ := by
  have a : ‖correct P - P‖ ≤ ‖P.det-1‖ := by
    have e : correct P - P = P * (phase (conj P.det) - 1) := by rw [correct,mul_sub,mul_one]
    rw [e]
    apply (left_contraction p _).trans
    apply (phase_error _).trans
    rw [←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj,map_one]
  have b := det_error u p d
  have c := norm_sub_le_norm_sub_add_norm_sub (correct P) P U
  linarith


theorem basis_norm (i j : Fin (n+1)) (z : ℂ) :
    ‖stdBasisMatrix i j z‖ = ‖z‖ := by
  let E : M n := stdBasisMatrix j j 1
  have a : ‖E‖ = 1 := by
    have v : Eᴴ * E = E := by simp [E,conjTranspose_stdBasisMatrix]
    have t := l2_opNorm_conjTranspose_mul_self E
    rw [v] at t
    have p : 0 < ‖E‖ := by
      apply norm_pos_iff.mpr
      intro h
      have := congrArg (fun X : M n => X j j) h
      simp [E] at this
    nlinarith
  let T : M n := stdBasisMatrix i j 1
  have b : Tᴴ*T = E := by simp [T,E,conjTranspose_stdBasisMatrix]
  have c := l2_opNorm_conjTranspose_mul_self T
  rw [b,a] at c
  have d : ‖T‖ = 1 := by nlinarith [norm_nonneg T]
  have e : stdBasisMatrix i j z = z • T := by simp [T,smul_stdBasisMatrix]
  rw [e,norm_smul,d,mul_one]

theorem op_entry (A : M n) (i j : Fin (n+1)) : ‖A i j‖ ≤ ‖A‖ := by
  let I : M n := stdBasisMatrix i i 1
  let J : M n := stdBasisMatrix j j 1
  have b := (norm_mul_le (I*A) J).trans (mul_le_mul_of_nonneg_right (norm_mul_le I A) (norm_nonneg J))
  simpa [I,J,basis_norm] using b

theorem op_of_entries (A : M n) (hn : n = 7) {r : ℝ} (h : ∀ i j, ‖A i j‖ ≤ r) :
    ‖A‖ ≤ 64*r := by
  calc
    _ = ‖∑ i, ∑ j, stdBasisMatrix i j (A i j)‖ := congrArg _ (matrix_eq_sum_stdBasisMatrix A)
    _ ≤ ∑ _i : Fin (n+1), ∑ _j : Fin (n+1), r := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum; intro i _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum; intro j _
      rw [basis_norm]
      exact h i j
    _ = _ := by simp [hn]; ring

def frobenius (A : M n) := Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)

theorem frob_op (A : M n) (hn : n = 7) : frobenius A ≤ 8*‖A‖ := by
  unfold frobenius
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin (n+1), ∑ _j : Fin (n+1), ‖A‖^2 := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      exact pow_le_pow_left₀ (norm_nonneg _) (op_entry A i j) _
    _ = _ := by simp [hn]; ring

def rounded (p : ℕ) (a b : F) (z : ℂ) : ℂ :=
  ⟨(congrRound p a z.re : ℝ) / 2^(p+54), (congrRound p b z.im : ℝ) / 2^(p+54)⟩

def roundMatrix (p : ℕ) (X Y : Mat F n) (R : M n) : M n :=
  Matrix.of fun i j => rounded p ((X i j + Y i j)/2) ((X i j - Y i j)/(2*469)) (R i j)

theorem round_error (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (h : ‖R-U‖ ≤ 1 / 2^(p+37)) : ‖roundMatrix p X Y R - U‖ < 1 / 2^(p+36) := by
  have a : ‖roundMatrix p X Y R-R‖ ≤ 64*(1 / Budget.grid p) := by
    apply op_of_entries _ hn
    intro i j
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [sub_apply,Complex.sub_re,Complex.sub_im,roundMatrix,of_apply,rounded]
    refine (add_le_add (congrRound_error _ _ _) (congrRound_error _ _ _)).trans ?_
    have := Budget.grid_pos p
    simp only [one_div,mul_inv]
    exact le_of_eq (by ring)
  have k : 64*(1 / Budget.grid p) + 1 / 2^(p+37) < 1 / (2:ℝ)^(p+36) := by
    unfold Budget.grid
    rw [pow_add,pow_add,pow_add]
    simp only [one_div,mul_inv,div_eq_mul_inv]
    linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  exact (norm_sub_le_norm_sub_add_norm_sub _ R _).trans_lt ((add_le_add a h).trans_lt k)

def project (D C : M n) := lift D (1-H ((1+D*C)⁻¹))⁻¹

theorem regular_chart (C U D : M n) (hn : n = 7) (u : good U) (d : good D)
    (ds : D*D = 1) (hc : ‖C-U‖ < 1/512) (hd : 1 ≤ ‖det (1+D*C)‖) :
    IsUnit (1+D*C) ∧ ‖(1+D*C)⁻¹‖ ≤ 256 ∧
    IsUnit (1+D*U) ∧ ‖(1+D*U)⁻¹‖ < 512 ∧
    good (project D C) ∧ ‖project D C - U‖ ≤ 512*‖C-U‖ := by
  let A := 1+D*C
  let Y := A⁻¹
  let W := (1-H Y)⁻¹
  let E := D*(C-U)
  have e : ‖E‖ ≤ ‖C-U‖ := left_contraction d _
  have z : A = 1+D*U+E := by unfold A E; noncomm_ring
  have g : good (D*U) := good_mul d u
  have t : ‖A‖ ≤ 21/10 := by
    rw [z]
    have b := norm_add_le (1:M n) (D*U)
    rw [norm_one,norm_good g] at b
    linarith [norm_add_le (1+D*U) E]
  have v : IsUnit A.det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by linarith : 0 < ‖A.det‖))
  have l : A*Y = 1 := mul_nonsing_inv A v
  have q : ‖Y‖ ≤ 256 := by
    refine (chart_bound l hd).trans ((pow_le_pow_left₀ (norm_nonneg _) t n).trans ?_)
    rw [hn]; norm_num
  have b := perturb l q (e.trans_lt hc)
  rw [show A-E = 1+D*U by rw [z,add_sub_cancel_right]] at b
  have w : (1-H Y)*W = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (cayley_exists Y))
  refine ⟨(isUnit_iff_isUnit_det _).mpr v,q,b.1,b.2,lift_good d w,?_⟩
  have m : project D C - U = D*((W+W-1)-D*U) := by
    rw [mul_sub,←mul_assoc D D,ds,one_mul]; rfl
  rw [m]
  refine (left_contraction d _).trans ((cayley_error g (show (1+D*U+E)*Y=1 by rwa [←z]) w).trans ?_)
  exact mul_le_mul (by linarith) e (norm_nonneg _) (by norm_num)

/-- Analytic part of Proposition 5.1. Rounding goes directly to the chosen
residue classes. All norms here use the Euclidean operator norm. -/
theorem proxy_approximation (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (u : good U) (du : U.det = 1) (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    let C := roundMatrix p X Y R
    ∃ s : Fin (n+1) → ℂ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let D := diagonal s
      let V := correct (project D C)
      IsUnit (1+D*C) ∧ good V ∧ V.det = 1 ∧ frobenius (V-U) < Budget.eta p / 4096 := by
  let C := roundMatrix p X Y R
  obtain ⟨s,hs,d,ds,hd⟩ := choose_signs C
  let D := diagonal s
  let V := correct (project D C)
  have c : ‖C-U‖ < 1 / 2^(p+36) := round_error p X Y R U hn h
  have δ : 1 / (2:ℝ)^(p+36) < 1 / 512 := by
    have k : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    rw [pow_add]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨a,_,_,_,g,b⟩ := regular_chart C U D hn u d ds (c.trans δ) hd
  obtain ⟨v,w⟩ := correct_special g
  refine ⟨s,hs,a,v,w,?_⟩
  have t : ‖V-U‖ ≤ 9*‖project D C-U‖ := by
    have k := correct_error u g du
    rwa [show (n:ℝ)+2 = 9 by rw [hn]; norm_num] at k
  have f : 8 * (9 * (512 * (1 / (2:ℝ)^(p+36)))) < Budget.eta p / 4096 := by
    unfold Budget.eta
    rw [pow_add]
    simp only [one_div,mul_inv,div_eq_mul_inv]
    linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  change frobenius (V-U) < _
  linarith [frob_op (V-U) hn]


section Presentation
variable {k : Type} [Field k]

/-- The two characteristic-zero numerator polynomials. In the split residue
field, B' is computed from the *other* factor before transposing. -/
def polyX {K : Type} [CommRing K] (s : K) (B B' : Mat K n) :=
  B'*B + s • (B'-B)
def polyZ {K : Type} [CommRing K] (s : K) (B B' : Mat K n) :=
  det (polyX s B B') * det (polyX (-s) B B')
def polyN {K : Type} [CommRing K] (s : K) (D B B' : Mat K n) :=
  let X := polyX s B B'
  let L := B * adjugate X * B'
  let z' := det (polyX (-s) B B')
  D * (L+L-X.det • 1) * diagonal (fun i => if i = Fin.last n then D.det * X.det else z')

theorem map_scalar {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (s : K)
    (A : Mat K n) : f.mapMatrix (s • A) = f s • f.mapMatrix A := by
  ext i j; simp

theorem map_X {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (s : K) (B B' : Mat K n) :
    f.mapMatrix (polyX s B B') = polyX (f s) (f.mapMatrix B) (f.mapMatrix B') := by
  unfold polyX; rw [map_add,map_mul,map_scalar,map_sub]

theorem map_Z {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (s : K) (B B' : Mat K n) :
    f (polyZ s B B') = polyZ (f s) (f.mapMatrix B) (f.mapMatrix B') := by
  unfold polyZ; rw [map_mul,RingHom.map_det,RingHom.map_det,map_X,map_X,map_neg]

theorem map_N {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (s : K) (D B B' : Mat K n) :
    f.mapMatrix (polyN s D B B') = polyN (f s) (f.mapMatrix D) (f.mapMatrix B) (f.mapMatrix B') := by
  have e (g : Fin (n+1) → K) :
      f.mapMatrix (diagonal g) = diagonal (fun i => f (g i)) := by
    ext i j; simp [diagonal_apply,apply_ite f]
  simp only [polyN,map_mul,map_sub,map_add,map_scalar,map_one,RingHom.map_adjugate,
    RingHom.map_det,e,apply_ite f,map_X,map_neg]

theorem factor_X {A A' Y Y' : Mat k n} (s : k) (a : A*Y=1) (a' : A'*Y'=1) :
    polyX s (s • A) (s • A') = (s • A')*(1-(Y'-Y))*(s • A) ∧
    polyX (-s) (s • A) (s • A') = (s • A')*(1+(Y'-Y))*(s • A) := by
  have b := Matrix.mul_eq_one_comm.mp a
  have c : A' * (Y' - Y) * A = A - A' := by
    rw [mul_sub,a',sub_mul,one_mul,mul_assoc,b,mul_one]
  have e : A'*(1-(Y'-Y))*A = A'*A+(A'-A) := by
    rw [mul_sub,mul_one,sub_mul,c]; abel
  have g : A'*(1+(Y'-Y))*A = A'*A-(A'-A) := by
    rw [mul_add,mul_one,add_mul,c]; abel
  constructor <;> simp only [polyX,smul_mul,Matrix.mul_smul,neg_smul,e,g,
    smul_add,smul_sub]
  abel

/-- Formula (5.10) and the single integer denominator after phase correction,
valid over any field including the two finite-field components. -/
theorem evaluate_polynomials {s t : k} {D A A' Y Y' W : Mat k n}
    (hs : s ≠ 0) (ds : D*D=1) (a : A*Y=1) (a' : A'*Y'=1)
    (w : (1-(Y'-Y))*W=1) (pt : (lift D W).det*t=1) :
    polyZ s (s • A) (s • A') ≠ 0 ∧
    polyN s D (s • A) (s • A') = polyZ s (s • A) (s • A') • (lift D W * phase t) := by
  let B := s • A
  let C := s • A'
  let X := polyX s B C
  let X' := polyX (-s) B C
  let L := B * adjugate X * C
  let J := 1-(Y'-Y)
  let T := W+W-1
  let P := lift D W
  have f : X = C*J*B := (factor_X s a a').1
  have g : X' = C*(1+(Y'-Y))*B := (factor_X s a a').2
  have du (M N : Mat k n) (h : M*N=1) : M.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (Matrix.isUnit_of_right_inverse h))
  have cb : C.det ≠ 0 := by
    unfold C; rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hs) (du _ _ a')
  have z : X.det ≠ 0 := by
    rw [f,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero cb (du _ _ w))
      (by unfold B; rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hs) (du _ _ a))
  have l : L = X.det • W := by
    have aux : C*J*L = C*J*(X.det • W) := by
      unfold L
      rw [←mul_assoc,←mul_assoc,←f,mul_adjugate,smul_mul,one_mul,
        Matrix.mul_smul,mul_assoc,show J*W=1 from w,mul_one]
    exact (show IsUnit (C*J) from (isUnit_iff_isUnit_det _).mpr
      (by rw [det_mul]; exact (mul_ne_zero cb (du _ _ w)).isUnit)).mul_left_cancel aux
  have n₀ : D*(L+L-X.det • 1) = X.det • P := by
    rw [l,←smul_add,←smul_sub,Matrix.mul_smul]; rfl
  have jt : J*T = 1+(Y'-Y) := by
    unfold T; rw [mul_sub,mul_add,show J*W=1 from w,mul_one]; unfold J; abel
  have d₀ : D.det * D.det = 1 := by rw [←det_mul,ds,det_one]
  have detT : T.det * X.det = X'.det := by
    rw [f,g,←jt]; simp only [det_mul]; ring
  have dp : P.det * X.det = D.det * X'.det := by
    change (D*T).det * _ = _
    rw [det_mul,mul_assoc,detT]
  have dt : X'.det*t = D.det*X.det := by
    calc
      _ = D.det * ((D.det*X'.det)*t) := by rw [←mul_assoc,←mul_assoc,d₀,one_mul]
      _ = _ := by rw [←dp,mul_right_comm,show P.det*t=1 from pt,one_mul]
  have z' : X'.det ≠ 0 := by
    exact left_ne_zero_of_mul (dt.symm ▸ (mul_ne_zero (du _ _ ds) z) : X'.det*t ≠ 0)
  have last : diagonal (fun i => if i = Fin.last n then D.det*X.det else X'.det)
      = X'.det • phase t := by
    ext i j
    simp only [phase,smul_apply,smul_eq_mul,diagonal_apply]
    split_ifs <;> simp [dt]
  refine ⟨mul_ne_zero z z',?_⟩
  change D*(L+L-X.det • 1) * _ = (X.det*X'.det) • (P*phase t)
  rw [last,n₀,smul_mul,Matrix.mul_smul,MulAction.mul_smul]

theorem evaluate_split {s : k} {D V V' : Mat k n} (hs : s ≠ 0) (ds : D*D=1)
    (v : V' * (D*V) = 1) (u : IsUnit (1+D*V)) (h : (2:k) ≠ 0) (d : V.det=1) :
    polyZ s (s • (1+D*V)) (s • (1+V')) ≠ 0 ∧
    polyN s D (s • (1+D*V)) (s • (1+V')) =
      polyZ s (s • (1+D*V)) (s • (1+V')) • V := by
  let Y := (1+D*V)⁻¹
  let Y' := (1+V')⁻¹
  let W := (2:k)⁻¹ • (1+D*V)
  have a : (1+D*V)*Y = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)
  have u' : IsUnit (1+V') := by
    rw [show 1+V'= V'*(1+D*V) by rw [mul_add,mul_one,v,add_comm]]
    exact (Matrix.isUnit_of_right_inverse v).mul u
  have a' : (1+V')*Y' = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u')
  have f := Matrix.mul_eq_one_comm.mp a'
  have e := inverse_sum v f a
  have w : (1-(Y'-Y))*W=1 := by
    have b : 1-(Y'-Y) = Y+Y := by
      calc
        _ = Y'+Y-(Y'-Y) := by rw [e]
        _ = _ := by abel
    rw [b,add_mul,←mul_add]
    have c : W+W = 1+D*V := by
      rw [←two_smul k W]; unfold W; rw [smul_smul,mul_inv_cancel₀ h,one_smul]
    rw [c,Matrix.mul_eq_one_comm.mp a]
  have r := lift_retract ds v f a w
  have p := evaluate_polynomials hs ds a a' w (t:=1) (by rw [r,d,mul_one])
  rwa [r,phase_one,mul_one] at p

end Presentation


abbrev G := GaussianInt
abbrev emb := GaussianInt.toComplex
def plus : G →+* F := Zsqrtd.lift ⟨469,by rw [←sq,constants.1]; norm_num⟩
def minus : G →+* F := Zsqrtd.lift ⟨-469,by rw [neg_mul_neg,←sq,constants.1]; norm_num⟩

theorem plus_star (a : G) : plus (star a) = minus a := by
  change ((star a).re:F) + ((star a).im:F)*469 = (a.re:F) + (a.im:F)*(-469)
  simp

theorem plus_dagger (A : Mat G n) :
    plus.mapMatrix Aᴴ = (minus.mapMatrix A)ᵀ := by
  ext i j
  exact plus_star (A j i)

theorem emb_dagger (A : Mat G n) : emb.mapMatrix Aᴴ = (emb.mapMatrix A)ᴴ := by
  ext i j
  exact GaussianInt.toComplex_star (A j i)

def lattice (p : ℕ) (X Y : Mat F n) (R : M n) : Mat G n :=
  Matrix.of fun i j =>
    ⟨congrRound p ((X i j+Y i j)/2) (R i j).re,
     congrRound p ((X i j-Y i j)/(2*469)) (R i j).im⟩

theorem lattice_complex (p : ℕ) (X Y : Mat F n) (R : M n) :
    emb.mapMatrix (lattice p X Y R) = (2:ℂ)^(p+54) • roundMatrix p X Y R := by
  ext i j
  all_goals
    simp only [RingHom.mapMatrix_apply,map_apply,smul_apply,smul_eq_mul,lattice,roundMatrix,
      of_apply,rounded]
    have em : (2:ℂ)^(p+54) = Complex.ofReal ((2:ℝ)^(p+54)) := by simp
    have er : ((2:ℂ)^(p+54)).re = (2:ℝ)^(p+54) := by rw [em,Complex.ofReal_re]
    have ei : ((2:ℂ)^(p+54)).im = 0 := by rw [em,Complex.ofReal_im]
    apply Complex.ext <;> simp only [emb,GaussianInt.toComplex_def₂,Complex.mul_re,
      Complex.mul_im,er,ei,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    all_goals field_simp

theorem lattice_split (p : ℕ) (X Y : Mat F n) (R : M n) :
    plus.mapMatrix (lattice p X Y R) = (2:F)^(p+54) • X ∧
    minus.mapMatrix (lattice p X Y R) = (2:F)^(p+54) • Y := by
  constructor
  · ext i j
    change (((lattice p X Y R i j).re:F) + ((lattice p X Y R i j).im:F)*469) = (2:F)^(p+54)*X i j
    simp only [lattice,of_apply,congrRound_mod]
    conv => rhs; rw [← (split_residues (X i j) (Y i j)).1]
    ring
  · ext i j
    change (((lattice p X Y R i j).re:F) + ((lattice p X Y R i j).im:F)*(-469)) = (2:F)^(p+54)*Y i j
    simp only [lattice,of_apply,congrRound_mod]
    conv => rhs; rw [← (split_residues (X i j) (Y i j)).2]
    ring

def signs (k : Type) [CommRing k] (s : Fin (n+1) → Bool) : Mat k n :=
  diagonal fun i => if s i then 1 else -1

theorem signs_sq {k : Type} [CommRing k] (s : Fin (n+1) → Bool) :
    signs k s * signs k s = 1 := by
  unfold signs
  rw [diagonal_mul_diagonal]
  apply Eq.trans _ diagonal_one
  apply congrArg Matrix.diagonal
  funext i
  cases h : s i <;> simp

theorem signs_map {k l : Type} [CommRing k] [CommRing l] (f : k →+* l)
    (s : Fin (n+1) → Bool) : f.mapMatrix (signs k s) = signs l s := by
  ext i j; simp [signs,diagonal_apply,apply_ite f]

theorem signs_good (s : Fin (n+1) → Bool) : good (signs ℂ s) := by
  have e : (signs ℂ s)ᴴ = signs ℂ s := by
    ext i j
    by_cases h : i = j
    · subst j; cases e : s i <;> simp [signs,e]
    · simp [signs,diagonal_apply,h,Ne.symm h]
  unfold good
  rw [e,signs_sq]

def chartG (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool) : Mat G n :=
  (2:G)^(p+54) • (1:Mat G n) + signs G s * lattice p X Y R

theorem chartG_complex (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool) :
    emb.mapMatrix (chartG p X Y R s) =
    (2:ℂ)^(p+54) • (1+ signs ℂ s * roundMatrix p X Y R) := by
  rw [chartG,map_add,map_scalar,map_pow,map_ofNat,map_one,map_mul,signs_map,lattice_complex,
    Matrix.mul_smul,smul_add]

theorem chartG_split (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool) :
    plus.mapMatrix (chartG p X Y R s) = (2:F)^(p+54) • (1+signs F s*X) ∧
    plus.mapMatrix (chartG p X Y R s)ᴴ = (2:F)^(p+54) • (1+(signs F s*Y)ᵀ) := by
  constructor
  · rw [chartG,map_add,map_scalar,map_pow,map_ofNat,map_one,map_mul,signs_map,
      (lattice_split p X Y R).1,Matrix.mul_smul,smul_add]
  · rw [plus_dagger,chartG,map_add,map_scalar,map_pow,map_ofNat,map_one,map_mul,signs_map,
      (lattice_split p X Y R).2,Matrix.mul_smul,←smul_add,transpose_smul,transpose_add,transpose_one]

theorem gaussian_denominator (p : ℕ) (B : Mat G n) :
    polyZ ((2:G)^(p+54)) B Bᴴ =
      ((polyX ((2:G)^(p+54)) B Bᴴ).det.norm : G) := by
  let S := (2:G)^(p+54)
  have h : (polyX S B Bᴴ)ᴴ = polyX (-S) B Bᴴ := by
    simp only [S,polyX,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_smul,conjTranspose_sub,star_pow,star_ofNat,neg_smul,←smul_neg,neg_sub]
  unfold polyZ
  rw [Zsqrtd.norm_eq_mul_conj,←det_conjTranspose,h]


def denomG (p : ℕ) (B : Mat G n) : ℤ := (polyX ((2:G)^(p+54)) B Bᴴ).det.norm
def numerG (p : ℕ) (s : Fin (n+1) → Bool) (B : Mat G n) :=
  polyN ((2:G)^(p+54)) (signs G s) B Bᴴ

theorem sign_transpose (s : Fin (n+1) → Bool) : (signs F s)ᵀ = signs F s :=
  diagonal_transpose _

theorem split_result (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool)
    (u : Yᵀ*X=1) (d : X.det=1) (v : IsUnit (1+signs F s*X)) :
    let B := chartG p X Y R s
    (denomG p B : F) ≠ 0 ∧ plus.mapMatrix (numerG p s B) = (denomG p B : F) • X := by
  let B := chartG p X Y R s
  have eq : (signs F s*Y)ᵀ*(signs F s*X) = 1 := by
    rw [transpose_mul,sign_transpose,mul_assoc,←mul_assoc (signs F s),signs_sq,one_mul,u]
  have two : (2:F) ≠ 0 := by decide
  have e := evaluate_split (pow_ne_zero (p+54) two) (signs_sq s) eq v two d
  have h : (denomG p B : F) = polyZ ((2:F)^(p+54))
      ((2:F)^(p+54) • (1+signs F s*X)) ((2:F)^(p+54) • (1+(signs F s*Y)ᵀ)) := by
    have a := map_Z plus ((2:G)^(p+54)) B Bᴴ
    rw [gaussian_denominator,map_intCast,map_pow,map_ofNat,(chartG_split p X Y R s).1,
      (chartG_split p X Y R s).2] at a
    exact a
  change (denomG p B : F) ≠ 0 ∧ plus.mapMatrix (numerG p s B) = (denomG p B : F) • X
  rw [h,numerG,map_N,map_pow,map_ofNat,signs_map,(chartG_split p X Y R s).1,
    (chartG_split p X Y R s).2]
  exact e

theorem complex_result (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool)
    (u : IsUnit (1+signs ℂ s*roundMatrix p X Y R)) :
    let B := chartG p X Y R s
    emb.mapMatrix (numerG p s B) =
      (denomG p B : ℂ) • correct (project (signs ℂ s) (roundMatrix p X Y R)) := by
  let B := chartG p X Y R s
  let A := 1+signs ℂ s*roundMatrix p X Y R
  let W := (1-H A⁻¹)⁻¹
  let P := lift (signs ℂ s) W
  have l : A*A⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)
  have r : Aᴴ*(A⁻¹)ᴴ = 1 := by rw [←conjTranspose_mul,Matrix.mul_eq_one_comm.mp l,conjTranspose_one]
  have w : (1-((A⁻¹)ᴴ-A⁻¹))*W=1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (cayley_exists A⁻¹))
  have g : good P := lift_good (signs_good s) w
  have pt : P.det * conj P.det = 1 := by rw [mul_comm]; exact det_good g
  have e := evaluate_polynomials (show (2:ℂ)^(p+54) ≠ 0 by norm_num) (signs_sq s) l r w pt
  have f : emb.mapMatrix Bᴴ = (2:ℂ)^(p+54) • Aᴴ := by
    rw [emb_dagger,chartG_complex,conjTranspose_smul,star_pow,star_ofNat]
  have h := map_Z emb ((2:G)^(p+54)) B Bᴴ
  rw [gaussian_denominator,map_intCast,map_pow,map_ofNat,f,chartG_complex] at h
  change emb.mapMatrix (numerG p s B) = (denomG p B : ℂ) • correct P
  unfold denomG
  rw [h,numerG,map_N,map_pow,map_ofNat,signs_map,f,chartG_complex]
  exact e.2

theorem X_norm_bound {B : M n} {S : ℂ} (hs : 0 < ‖S‖) (b : ‖B‖ ≤ (5/2)*‖S‖) :
    ‖polyX S B Bᴴ‖ < 12*‖S‖^2 := by
  unfold polyX
  apply (norm_add_le _ _).trans_lt
  rw [l2_opNorm_conjTranspose_mul_self,norm_smul]
  have t := norm_sub_le Bᴴ B
  rw [l2_opNorm_conjTranspose] at t
  have n₁ := mul_self_le_mul_self (norm_nonneg _) b
  have n₂ := mul_le_mul_of_nonneg_left t hs.le
  have n₃ := mul_le_mul_of_nonneg_left b hs.le
  nlinarith [sq_pos_of_pos hs]

theorem denom_bound (p : ℕ) (X Y : Mat F n) (R U : M n) (s : Fin (n+1) → Bool)
    (hn : n = 7) (u : good U) (h : ‖R-U‖ ≤ 1/2^(p+37)) :
    (denomG p (chartG p X Y R s) : ℝ) < 2^(32*p+1792) := by
  let B := chartG p X Y R s
  let C := roundMatrix p X Y R
  let D := signs ℂ s
  let S := (2:ℂ)^(p+54)
  have c : ‖C-U‖ < 1/2^(p+36) := round_error p X Y R U hn h
  have k : 1 / (2:ℝ)^(p+36) ≤ 1/2 := by
    have t : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
    rw [pow_add]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have v : ‖C‖ ≤ 3/2 := by
    have t := norm_sub_norm_le C U
    rw [norm_good u] at t
    linarith
  have r : ‖1+D*C‖ ≤ 5/2 := by
    have b := norm_add_le (1:M n) (D*C)
    rw [norm_one] at b
    have q : ‖D*C‖ ≤ ‖C‖ := left_contraction (signs_good s) _
    linarith
  have b : ‖emb.mapMatrix B‖ ≤ (5/2)*‖S‖ := by
    rw [chartG_complex,norm_smul,mul_comm (5/2:ℝ)]
    exact mul_le_mul_of_nonneg_left r (norm_nonneg _)
  have a := X_norm_bound (S:=S) (norm_pos_iff.mpr (by unfold S; norm_num)) b
  let L := polyX S (emb.mapMatrix B) (emb.mapMatrix B)ᴴ
  have t : ‖L.det‖^2 ≤ (12 * ‖S‖^2)^16 := by
    have k₁ := (det_bound L).trans (pow_le_pow_left₀ (norm_nonneg _) a.le (n+1))
    have k₂ := pow_le_pow_left₀ (norm_nonneg _) k₁ 2
    rw [←pow_mul,show (n+1)*2=16 by omega] at k₂
    exact k₂
  have eq : (denomG p B : ℝ) = ‖L.det‖^2 := by
    unfold denomG
    rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
    change ‖emb _‖ ^ 2 = _
    rw [RingHom.map_det,map_X,map_pow,map_ofNat,emb_dagger]
  rw [eq]
  apply t.trans_lt
  have sn : ‖S‖ = (2:ℝ)^(p+54) := by simp [S]
  rw [sn]
  exact denominator_budget p


theorem minus_dagger (A : Mat G n) :
    minus.mapMatrix Aᴴ = (plus.mapMatrix A)ᵀ := by
  ext i j
  change minus (star (A j i)) = plus (A j i)
  rw [←plus_star,star_star]

theorem split_second (p : ℕ) (X Y : Mat F n) (R : M n) (s : Fin (n+1) → Bool)
    (u : Yᵀ*X=1) (d : Y.det=1) (v : IsUnit (1+signs F s*X)) :
    let B := chartG p X Y R s
    minus.mapMatrix (numerG p s B) = (denomG p B : F) • Y := by
  let B := chartG p X Y R s
  have t : Xᵀ*Y=1 := by rw [←transpose_transpose Y,←transpose_mul,u,transpose_one]
  have eq : (signs F s*X)ᵀ*(signs F s*Y) = 1 := by
    rw [transpose_mul,sign_transpose,mul_assoc,←mul_assoc (signs F s),signs_sq,one_mul,t]
  have ux : IsUnit (1+signs F s*Y) := by
    have vx : IsUnit ((1+signs F s*X)ᵀ) := by
      rw [isUnit_iff_isUnit_det,det_transpose]; exact (isUnit_iff_isUnit_det _).mp v
    rw [show 1+signs F s*Y=(1+signs F s*X)ᵀ*(signs F s*Y) by
      rw [transpose_add,transpose_one,add_mul,one_mul,eq,add_comm (1:Mat F n)]]
    exact vx.mul (Matrix.isUnit_of_left_inverse eq)
  have two : (2:F) ≠ 0 := by decide
  have e := evaluate_split (pow_ne_zero (p+54) two) (signs_sq s) eq ux two d
  have l : minus.mapMatrix B = (2:F)^(p+54) • (1+signs F s*Y) := by
    unfold B
    rw [chartG,map_add,map_scalar,map_pow,map_ofNat,map_one,map_mul,signs_map,
      (lattice_split p X Y R).2,Matrix.mul_smul,smul_add]
  have r : minus.mapMatrix Bᴴ = (2:F)^(p+54) • (1+(signs F s*X)ᵀ) := by
    rw [minus_dagger,(chartG_split p X Y R s).1,transpose_smul,transpose_add,transpose_one]
  have a := map_Z minus ((2:G)^(p+54)) B Bᴴ
  rw [gaussian_denominator,map_intCast,map_pow,map_ofNat,l,r] at a
  change minus.mapMatrix (numerG p s B) = (denomG p B : F) • Y
  unfold denomG
  rw [a,numerG,map_N,map_pow,map_ofNat,signs_map,l,r]
  exact e.2

theorem chart_from_product (X : Mat F n)
    (c : (∏ s : Fin (n+1) → Bool, (1+signs F s*X).det) = 553)
    (s : Fin (n+1) → Bool) : IsUnit (1+signs F s*X) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro h
  have e : (∏ t : Fin (n+1) → Bool, (1+signs F t*X).det) = 0 :=
    Finset.prod_eq_zero (mem_univ s) h
  exact (by decide : (553:F) ≠ 0) (c.symm.trans e)

theorem numerator_bound {N : Mat G n} {V : M n} {d : ℤ} (hd : 0 < d)
    (b : emb.mapMatrix N = (d:ℂ) • V) (v : good V) (i j : Fin (n+1)) :
    |(N i j).re| ≤ d ∧ |(N i j).im| ≤ d := by
  have h : ‖(N i j:ℂ)‖ ≤ (d:ℝ) := by
    change ‖emb.mapMatrix N i j‖ ≤ (d:ℝ)
    rw [b,smul_apply,smul_eq_mul,norm_mul]
    have a := op_entry V i j
    rw [norm_good v] at a
    have dd : ‖(d:ℂ)‖ = (d:ℝ) := by
      rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by exact_mod_cast hd)]
    rw [dd]
    exact mul_le_of_le_one_right (by positivity) a
  have a := (Complex.abs_re_le_norm (N i j:ℂ)).trans h
  have c := (Complex.abs_im_le_norm (N i j:ℂ)).trans h
  rw [←GaussianInt.to_real_re] at a
  rw [←GaussianInt.to_real_im] at c
  exact ⟨by exact_mod_cast a,by exact_mod_cast c⟩


/-- Regularization with fixed finite certificate inputs (5.3)–(5.4). -/
theorem rational_proxy (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (u : good U) (du : U.det = 1) (h : ‖R-U‖ ≤ 1 / 2^(p+37))
    (xy : Yᵀ*X=1) (dx : X.det=1) (dy : Y.det=1)
    (prod : (∏ s : Fin (n+1) → Bool, (1+signs F s*X).det) = 553) :
    ∃ s : Fin (n+1) → Bool,
      let B := chartG p X Y R s
      let N := numerG p s B
      let d := denomG p B
      let V := correct (project (signs ℂ s) (roundMatrix p X Y R))
      good V ∧ V.det = 1 ∧ frobenius (V-U) < Budget.eta p / 4096 ∧
      0 < d ∧ (d:ℝ) < 2^(32*p+1792) ∧ emb.mapMatrix N = (d:ℂ) • V ∧
      (∀ i j, |(N i j).re| ≤ d ∧ |(N i j).im| ≤ d) ∧
      (d:F) ≠ 0 ∧ plus.mapMatrix N = (d:F) • X ∧ minus.mapMatrix N = (d:F) • Y := by
  classical
  obtain ⟨a,ha,b⟩ := proxy_approximation p X Y R U hn u du h
  let s : Fin (n+1) → Bool := fun i => decide (a i = 1)
  have eq : diagonal a = signs ℂ s := by
    unfold signs
    apply congrArg Matrix.diagonal
    funext i
    rcases ha i with e|e <;> norm_num [s,e]
  dsimp only at b
  rw [eq] at b
  obtain ⟨hc,g,d,f⟩ := b
  let B := chartG p X Y R s
  have v := chart_from_product X prod s
  obtain ⟨nn,m⟩ := split_result p X Y R s xy dx v
  have nd : denomG p B ≠ 0 := fun e => nn (by rw [show denomG p (chartG p X Y R s) = 0 from e,Int.cast_zero])
  have pos : 0 < denomG p B := lt_of_le_of_ne (GaussianInt.norm_nonneg _) (Ne.symm nd)
  have z := complex_result p X Y R s hc
  exact ⟨s,g,d,f,pos,denom_bound p X Y R U s hn u h,z,
    numerator_bound pos z g,nn,m,split_second p X Y R s xy dy v⟩

theorem nonzero_of_plus {a : G} (h : plus a ≠ 0) : emb a ≠ 0 := by
  intro ha
  have z : a = 0 := by
    have r := congrArg Complex.re ha
    have i := congrArg Complex.im ha
    change (a:ℂ).re = (0:ℂ).re at r
    change (a:ℂ).im = (0:ℂ).im at i
    rw [←GaussianInt.to_real_re,Complex.zero_re] at r
    rw [←GaussianInt.to_real_im,Complex.zero_im] at i
    exact Zsqrtd.ext (Int.cast_eq_zero.mp r) (Int.cast_eq_zero.mp i)
  exact h (by rw [z,map_zero])




theorem twist (X Y : Mat F n) (hn : n = 7) (xy : Yᵀ*X=1) (dx : X.det=1) (dy : Y.det=1) :
    ((247:F) • Y)ᵀ*((192:F) • X) = 1 ∧
    ((192:F) • X).det=1 ∧ ((247:F) • Y).det=1 := by
  refine ⟨?_,?_,?_⟩
  · rw [transpose_smul,smul_mul,Matrix.mul_smul,xy,smul_smul,
      show (247:F)*192=1 by decide,one_smul]
  · rw [det_smul,dx,Fintype.card_fin]
    rw [show n+1=8 by omega]; decide
  · rw [det_smul,dy,Fintype.card_fin]
    rw [show n+1=8 by omega]; decide

/-- A reduction relation, closed under the arithmetic operations used
to evaluate polynomial tests, including inverses of units. -/
def reduces (x : ℂ) (a : F) : Prop :=
  ∃ u v : G, plus v ≠ 0 ∧ emb u = emb v*x ∧ plus u = plus v*a

theorem reduces_add {x y : ℂ} {a b : F} (h : reduces x a) (k : reduces y b) :
    reduces (x+y) (a+b) := by
  obtain ⟨u,v,p,r,s⟩ := h
  obtain ⟨w,t,q,l,m⟩ := k
  refine ⟨u*t+v*w,v*t,by rw [map_mul]; exact mul_ne_zero p q,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,r,l]; ring
  · rw [map_add,map_mul,map_mul,map_mul,s,m]; ring

theorem reduces_mul {x y : ℂ} {a b : F} (h : reduces x a) (k : reduces y b) :
    reduces (x*y) (a*b) := by
  obtain ⟨u,v,p,r,s⟩ := h
  obtain ⟨w,t,q,l,m⟩ := k
  refine ⟨u*w,v*t,by rw [map_mul]; exact mul_ne_zero p q,?_,?_⟩
  · rw [map_mul,map_mul,r,l]; ring
  · rw [map_mul,map_mul,s,m]; ring

theorem reduces_nonzero {x : ℂ} {a : F} (h : reduces x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨u,v,p,r,s⟩ := h
  have n : plus u ≠ 0 := by rw [s]; exact mul_ne_zero p ha
  exact right_ne_zero_of_mul (show emb v*x ≠ 0 by rw [←r]; exact nonzero_of_plus n)

theorem reduces_inv {x : ℂ} {a : F} (h : reduces x a) (ha : a ≠ 0) : reduces x⁻¹ a⁻¹ := by
  have hx := reduces_nonzero h ha
  obtain ⟨u,v,p,r,s⟩ := h
  exact ⟨v,u,by rw [s]; exact mul_ne_zero p ha,by rw [r,mul_inv_cancel_right₀ hx],
    by rw [s,mul_inv_cancel_right₀ ha]⟩

theorem reduces_entries {V : M n} {X Y : Mat F n} {N : Mat G n} {d : ℤ}
    (z : emb.mapMatrix N = (d:ℂ) • V) (h : (d:F) ≠ 0)
    (x : plus.mapMatrix N = (d:F) • X) (y : minus.mapMatrix N = (d:F) • Y)
    (i j : Fin (n+1)) : reduces (V i j) (X i j) ∧ reduces (conj (V i j)) (Y i j) := by
  have a : emb (N i j) = (d:ℂ) * V i j := congrArg (fun A : M n => A i j) z
  have b : plus (N i j) = (d:F) * X i j := congrArg (fun A : Mat F n => A i j) x
  have c : minus (N i j) = (d:F) * Y i j := congrArg (fun A : Mat F n => A i j) y
  refine ⟨⟨N i j,d,by rwa [map_intCast],by rwa [map_intCast],by rwa [map_intCast]⟩,
    ⟨star (N i j),d,by rwa [map_intCast],?_,by rwa [plus_star,map_intCast]⟩⟩
  rw [map_intCast,show emb (star (N i j)) = conj (emb (N i j)) from GaussianInt.toComplex_star _,
    a,map_mul,map_intCast]

end SU8.Proxy

