import SU8.Fiber
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
open Matrix
open scoped Matrix ComplexConjugate
noncomputable section
namespace SU8.Fiber
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-! A rational matrix path in the stabilizer. A single phase avoids all poles
on a radial segment. No continuity of the choice of that phase is needed. -/

theorem choose_phase (X : M) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ 0 < z.re ∧ IsUnit (X + z • (1 : M)) := by
  by_contra! h
  have hi : {z : ℂ | (-X).charpoly.IsRoot z}.Infinite := by
    apply Set.Infinite.of_image Complex.re
    refine Set.Infinite.mono ?_ (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1))
    intro t ht
    let z : ℂ := ⟨t,Real.sqrt (1-t^2)⟩
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hz : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      change t*t + Real.sqrt (1-t^2)*Real.sqrt (1-t^2) = 1
      rw [Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)]
      ring
    have hu := h z hz ht0
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,not_not] at hu
    refine ⟨z,?_,rfl⟩
    change Polynomial.eval z (-X).charpoly = 0
    rw [charpoly,eval_det,matPolyEquiv_charmatrix,Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add, add_comm,
      scalar_apply, ← smul_one_eq_diagonal,hu]
  exact (-X).charpoly_monic.ne_zero (Polynomial.eq_zero_of_infinite_isRoot _ hi)

omit [DecidableEq n] in
private theorem dot_zero {v : n → ℂ} (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hh := congrArg Complex.re h
  simp only [dotProduct,Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum,Complex.ofReal_re,Complex.zero_re] at hh
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at hh
  funext i
  exact Complex.normSq_eq_zero.mp (hh i (Finset.mem_univ _))

def den (X : M) (a : ℂ) : M := 1 + conj a • X
def num (X : M) (a : ℂ) : M := X + a • (1 : M)
def phase (a : ℂ) : ℂ := (1 + conj a) / (1+a)
def step (X : M) (a : ℂ) : M := phase a • (num X a * (den X a)⁻¹)

theorem open_disk {X : M} (hx : Un X) {a : ℂ} (ha : Complex.normSq a < 1) :
    IsUnit (den X a) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v h
  apply sub_eq_zero.mp
  let w := u-v
  have hw : (den X a) *ᵥ w = 0 := by rw [show w = u-v from rfl,mulVec_sub,h,sub_self]
  rw [den,add_mulVec,one_mulVec,smul_mulVec_assoc,add_eq_zero_iff_eq_neg] at hw
  have hn : star w ⬝ᵥ w = (Complex.normSq a : ℂ) * (star w ⬝ᵥ w) := by
    calc
      _ = star (-(conj a • X *ᵥ w)) ⬝ᵥ (-(conj a • X *ᵥ w)) := by rw [← hw]
      _ = _ := by
        rw [star_neg,neg_dotProduct,dotProduct_neg,neg_neg,star_smul,
          smul_dotProduct,dotProduct_smul,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
          show Xᴴ*X = 1 from hx,one_mulVec,Complex.star_def]
        simp only [starRingEnd_self_apply,smul_eq_mul,← mul_assoc,Complex.mul_conj]
  change w = 0
  apply dot_zero
  by_contra hz
  have he := mul_right_cancel₀ hz (hn.symm.trans (one_mul _).symm)
  have he' : Complex.normSq a = 1 := by exact_mod_cast he
  exact ha.ne he'


theorem step_den (X : M) (a : ℂ) (h : IsUnit (den X a)) :
    step X a * den X a = phase a • num X a := by
  rw [step,Matrix.smul_mul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),Matrix.mul_one]

theorem gram_num_den {X : M} (hx : Un X) (a : ℂ) :
    (num X a)ᴴ * num X a = (den X a)ᴴ * den X a := by
  simp only [num,den,conjTranspose_add,conjTranspose_smul,Complex.star_def,
    starRingEnd_self_apply,conjTranspose_one,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,show Xᴴ*X = 1 from hx,Matrix.one_mul,
    Matrix.mul_one,smul_add,smul_smul]
  rw [mul_comm a (conj a)]
  abel

private theorem nonzero_conj {a : ℂ} (h : 1 + a ≠ 0) : 1 + conj a ≠ 0 := by
  rw [← map_one (starRingEnd ℂ),← map_add]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h

theorem step_unitary {X : M} (hx : Un X) (a : ℂ) (ha : 1 + a ≠ 0)
    (h : IsUnit (den X a)) : Un (step X a) := by
  have hd : IsUnit (den X a)ᴴ := by
    rw [isUnit_iff_isUnit_det,det_conjTranspose]
    exact ((isUnit_iff_isUnit_det _).mp h).star
  have hp : conj (phase a) * phase a = 1 := by
    simp only [phase,map_div₀,map_add,map_one,starRingEnd_self_apply]
    have h' := nonzero_conj ha
    field_simp
  unfold Un
  apply h.mul_right_cancel
  apply hd.mul_left_cancel
  rw [Matrix.one_mul, Matrix.mul_assoc (step X a)ᴴ,← Matrix.mul_assoc,
    ← conjTranspose_mul,step_den X a h,conjTranspose_smul,Complex.star_def,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,hp,one_smul,gram_num_den hx]

theorem step_commutes {D X : M} (hd : D*X = X*D) (a : ℂ)
    (h : IsUnit (den X a)) : D*step X a = step X a*D := by
  have h1 : D*den X a = den X a*D := by
    simp only [den,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hd,
      Matrix.one_mul,Matrix.mul_one]
  have h2 : D*num X a = num X a*D := by
    simp only [num,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hd,
      Matrix.one_mul,Matrix.mul_one]
  apply h.mul_right_cancel
  rw [Matrix.mul_assoc,step_den _ _ h,Matrix.mul_assoc,h1,← Matrix.mul_assoc,
    step_den _ _ h,Matrix.mul_smul,Matrix.smul_mul,h2]

theorem step_fixed {T X : M} (ht : X*T = T) (a : ℂ) (ha : 1+a ≠ 0)
    (h : IsUnit (den X a)) : step X a*T = T := by
  have h1 : den X a*T = (1 + conj a) • T := by
    rw [den, Matrix.add_mul, Matrix.smul_mul, ht, Matrix.one_mul, add_smul,one_smul]
  have h2 : num X a*T = (1 + a) • T := by
    rw [num, Matrix.add_mul, Matrix.smul_mul, ht, Matrix.one_mul, add_smul,one_smul]
  apply smul_right_injective M (nonzero_conj ha)
  change (1 + conj a) • (step X a*T) = (1 + conj a) • T
  rw [← Matrix.mul_smul,← h1,← Matrix.mul_assoc,step_den X a h,
    Matrix.smul_mul,h2,smul_smul,phase,div_mul_cancel₀ _ ha,h1]


theorem step_start (X : M) : step X 0 = X := by
  have h : IsUnit (den X 0) := by simp [den]
  simpa [den,phase,num] using step_den X 0 h

theorem step_finish (X : M) (z : ℂ) (hz : Complex.normSq z = 1)
    (ha : 1 + z ≠ 0) (hu : IsUnit (X + z • (1 : M))) :
    IsUnit (den X z) ∧ step X z = 1 := by
  have hs : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self,hz,Complex.ofReal_one]
  have hp : phase z = conj z := by
    rw [phase,div_eq_iff ha,mul_add,hs,mul_one,add_comm]
  have he : den X z = conj z • num X z := by
    rw [num,smul_add,smul_smul,hs,one_smul,add_comm,den]
  have hn : conj z ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hd : IsUnit (den X z) := by
    rw [he,isUnit_iff_isUnit_det,det_smul,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hn)
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu))
  refine ⟨hd,hd.mul_right_cancel ?_⟩
  rw [step_den X z hd, Matrix.one_mul,hp,he]

def radial (z : ℂ) (t : unitInterval) : ℂ := (t.val : ℂ) * z

omit [Fintype n] [DecidableEq n] in
private theorem radial_nz {z : ℂ} (hr : 0 < z.re) (t : unitInterval) :
    1 + radial z t ≠ 0 := by
  intro h
  have ha := congrArg Complex.re h
  simp [radial] at ha
  linarith [mul_nonneg t.property.1 hr.le]

theorem path_den (X : M) (hx : Un X) (z : ℂ)
    (hz : Complex.normSq z = 1) (hr : 0 < z.re)
    (hu : IsUnit (X + z • (1 : M))) (t : unitInterval) :
    IsUnit (den X (radial z t)) := by
  rcases lt_or_eq_of_le t.property.2 with h|h
  · apply open_disk hx
    rw [radial,Complex.normSq_mul,Complex.normSq_ofReal,hz,mul_one]
    nlinarith [t.property.1]
  · have ha := radial_nz hr t
    rw [radial,h,Complex.ofReal_one,one_mul] at ha ⊢
    exact (step_finish X z hz ha hu).1

theorem continuous_steps (X : M) (z : ℂ)
    (hr : 0 < z.re) (h : ∀ t : unitInterval, IsUnit (den X (radial z t))) :
    Continuous fun t : unitInterval => step X (radial z t) := by
  have hc : Continuous (radial z) :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  have hd : Continuous fun t : unitInterval => den X (radial z t) :=
    continuous_const.add ((Complex.continuous_conj.comp hc).smul continuous_const)
  have hi : Continuous fun t : unitInterval => (den X (radial z t))⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro t
    have hn := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (h t))
    exact (continuousAt_matrix_inv _ (by
      simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hn)).comp hd.continuousAt
  have hp : Continuous fun t : unitInterval => phase (radial z t) :=
    (continuous_const.add (Complex.continuous_conj.comp hc)).div
      (continuous_const.add hc) (radial_nz hr)
  have hn : Continuous fun t : unitInterval => num X (radial z t) :=
    continuous_const.add (hc.smul continuous_const)
  exact hp.smul (hn.matrix_mul hi)


/-- Path connectivity of the entire residual fiber. Every fixed subspace and
every eigenspace of D stays invariant throughout this path. The statement
does not require a spectral gap or nonsingularity of T. -/
theorem path_connected_coords {A B D T : M}
    (ha : Un A) (hb : Un B) (ht : Positive T) :
    IsPathConnected {R : M | Rel (A*D*Aᴴ) (B*T*Aᴴ) (-(B*D*Bᴴ)) R} := by
  refine ⟨B*Aᴴ,necessity ha hb ht,?_⟩
  intro R hR
  obtain ⟨X,hx,hc,hf,rfl⟩ := (residual_iff ha hb ht).mp hR
  obtain ⟨z,hz,hr,hu⟩ := choose_phase X
  have hd := path_den X hx z hz hr hu
  have h1 : radial z 1 = z := by change ((1:ℝ):ℂ)*z = z; simp
  have h0 : radial z 0 = 0 := by change ((0:ℝ):ℂ)*z = 0; simp
  have ha1 := radial_nz hr 1
  rw [h1] at ha1
  have hh := (step_finish X z hz ha1 hu).2
  let f : unitInterval → M := fun t => B*step X (radial z t)*Aᴴ
  have hfcont : Continuous f :=
    (continuous_const.matrix_mul (continuous_steps X z hr hd)).matrix_mul continuous_const
  have f0 : f 0 = B*X*Aᴴ := by dsimp only [f]; rw [h0, step_start]
  have f1 : f 1 = B*Aᴴ := by dsimp only [f]; rw [h1,hh,Matrix.mul_one]
  apply JoinedIn.symm
  refine ⟨⟨⟨f,hfcont⟩,f0,f1⟩,?_⟩
  intro t
  exact (residual_iff ha hb ht).mpr ⟨step X (radial z t),
    step_unitary hx _ (radial_nz hr t) (hd t), step_commutes hc _ (hd t),
    step_fixed hf _ (radial_nz hr t) (hd t), rfl⟩

/-- Lemma 2.2. Any nonempty relative fiber is path connected, with its
usual complex matrix topology. A reference CSD supplies the required point
by from_csd. -/
theorem relative_path_connected {H K J V : M} (hv : Rel H K J V) :
    IsPathConnected {R : M | Rel H K J R} := by
  have hi : Un (1 : M) := by simp [Un]
  have h := path_connected_coords (D:=H) hi hv.1 hv.2.1
  have hj : -(V*H*Vᴴ) = J := by
    rw [← neg_mul,← hv.2.2,Matrix.mul_assoc,hv.1.right,Matrix.mul_one]
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,← Matrix.mul_assoc,
      hv.1.right,Matrix.one_mul,hj] at h
  exact h


theorem entry_bound {X : M} (hx : Un X) (i j : n) : ‖X i j‖ ≤ 1 := by
  have he := congrArg (fun A : M => (A j j).re) (show Xᴴ * X = 1 from hx)
  simp only [Matrix.one_apply_eq,Complex.one_re,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re] at he
  have h : Complex.normSq (X i j) ≤ 1 := by
    rw [← he]
    exact Finset.single_le_sum (f:=fun k => Complex.normSq (X k j))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [← Complex.sq_norm] at h
  nlinarith

theorem relative_closed (H K J : M) : IsClosed {R : M | Rel H K J R} := by
  by_cases h : ∃ V, Rel H K J V
  · obtain ⟨V,hv⟩ := h
    have he : {R : M | Rel H K J R} =
        {R : M | Rᴴ*R = 1} ∩ ({R : M | Rᴴ*K = Vᴴ*K} ∩ {R : M | J*R = -(R*H)}) := by
      ext R
      constructor
      · intro hr
        exact ⟨hr.1,polar_unique hr hv,hr.2.2⟩
      · rintro ⟨hu,hk,hj⟩
        have hkv : Rᴴ*K = Vᴴ*K := hk
        exact ⟨hu, hkv.symm ▸ hv.2.1, hj⟩
    rw [he]
    exact (isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const).inter ((isClosed_eq
        (continuous_id.matrix_conjTranspose.matrix_mul continuous_const) continuous_const).inter
          (isClosed_eq (continuous_const.matrix_mul continuous_id)
          (continuous_id.matrix_mul continuous_const).neg))
  · have he : {R : M | Rel H K J R} = ∅ := by
      ext R
      exact iff_of_false (fun hr => h ⟨R,hr⟩) (by simp)
    rw [he]
    exact isClosed_empty

/-- Compactness holds whether or not a reference factorization is given. -/
theorem relative_compact (H K J : M) : IsCompact {R : M | Rel H K J R} := by
  let ball := Metric.closedBall (0:ℂ) 1
  let row := (Set.univ : Set n).pi fun _ => ball
  let rect : Set M := (Set.univ : Set n).pi fun _ => row
  have hc : IsCompact row :=
    isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1)
  have hd : IsCompact rect := isCompact_univ_pi (fun _ => hc)
  apply hd.of_isClosed_subset (relative_closed H K J)
  intro R hr i _ j _
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact entry_bound hr.1 i j)

/-- Full compactness and path connectivity for the relative fiber of a fixed CSD. -/
theorem csd_fiber_topology {A B C S P Q H K J : M} {U : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (cs : CS C S) (ha : Un A) (hb : Un B) (hp : Un P) (hq : Un Q)
    (hu : U = diag2 A B * core C S * diag2 P Q)
    (ho : obs U = fromBlocks H Kᴴ K J) :
    IsCompact {R : M | Rel H K J R} ∧ IsPathConnected {R : M | Rel H K J R} :=
  ⟨relative_compact _ _ _,relative_path_connected (from_csd cs ha hb hp hq hu ho)⟩

end SU8.Fiber

