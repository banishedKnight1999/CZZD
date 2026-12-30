import SU8.LocalSigns

/-! Sum of all jumps of a polynomial sign. The corrected
right-hand sign is locally constant, including at a multiple root. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

def descent (p : ℝ[X]) := sgn p.leadingCoeff - (-1:ℝ)^p.natDegree * sgn p.leadingCoeff

theorem infinity (hp : p ≠ 0) :
    ∀ᶠ y in atTop, sgn (p.eval y) = sgn p.leadingCoeff ∧ p.eval y ≠ 0 := by
  have a : p.reverse.eval 0 = p.leadingCoeff := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]
  have t : p.reverse.eval 0 ≠ 0 := a ▸ leadingCoeff_ne_zero.mpr hp
  have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).eventually
    (p.reverse.continuousAt.eventually (same_sign t))
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with y e y0
  letI := invertibleOfNonzero y0.ne'
  have d := eval₂_reverse_mul_pow (RingHom.id ℝ) y p
  rw [invOf_eq_inv] at d
  change p.reverse.eval y⁻¹ * y^p.natDegree = p.eval y at d
  rw [← d,times,pos (pow_pos y0 _),mul_one]
  exact ⟨e.1.trans (congrArg sgn a),mul_ne_zero e.2 (pow_pos y0 _).ne'⟩

theorem negativeInfinity (hp : p ≠ 0) :
    ∀ᶠ y in atTop, sgn (p.eval (-y)) = (-1:ℝ)^p.natDegree * sgn p.leadingCoeff ∧
      p.eval (-y) ≠ 0 := by
  have d : (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1:ℝ)^p.natDegree := by
    rw [leadingCoeff_comp (by simp),leadingCoeff_neg,leadingCoeff_X]
  have t : p.comp (-X) ≠ 0 := leadingCoeff_ne_zero.mp (d.symm ▸
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by simp))
  filter_upwards [infinity t] with y e
  rw [eval_comp,eval_neg,eval_X,d,times,sign_pow,neg (by norm_num : (-1:ℝ)<0),mul_comm] at e
  exact e

def step (p : ℝ[X]) (x y : ℝ) := if y ≤ x then rise p y else 0
def correct (p : ℝ[X]) (s : Finset ℝ) (x : ℝ) := atRight p x - ∑ y ∈ s, step p x y

theorem local_step (p : ℝ[X]) (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∑ z ∈ s.erase x, step p y z = ∑ z ∈ s.erase x, step p x z := by
  have g : ∀ᶠ y in 𝓝 x, ∀ z ∈ s.erase x, step p y z = step p x z := by
    rw [eventually_all_finset]
    intro z hz
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hz).1 with a|a
    · filter_upwards [eventually_gt_nhds a] with y b
      simp [step,a.le,b.le]
    filter_upwards [eventually_lt_nhds a] with y b
    simp [step,not_le.mpr a,not_le.mpr b]
  exact g.mono fun _ e => Finset.sum_congr rfl e

theorem sweep (hp : p ≠ 0) {s : Finset ℝ} (h : ∀ x, p.eval x = 0 → x ∈ s) :
    IsLocallyConstant (correct p s) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [nearby hp x,local_step p s x] with y g u
  by_cases e : y = x
  · rw [e]
  obtain ⟨a,b⟩ := g e
  rw [correct,correct,(outside a).1,b]
  by_cases t : x ∈ s
  · rw [← Finset.sum_erase_add s (step p y) t,← Finset.sum_erase_add s (step p x) t,u]
    rcases lt_or_gt_of_ne e with v|v
    · simp only [step,if_neg (not_lt.mpr v.le),if_neg (not_le.mpr v),le_refl,if_true,rise];ring
    · simp [step,v,v.le]
  rw [Finset.erase_eq_of_not_mem t] at u
  have w := outside (mt (h x) t)
  rw [u,w.1,w.2,ite_self]

theorem sweep_sum (hp : p ≠ 0) {s : Finset ℝ} (h : ∀ x, p.eval x = 0 → x ∈ s) :
    ∑ x ∈ s, rise p x = descent p := by
  have g : ∀ᶠ y in atTop, ∀ z ∈ s, z ≤ y ∧ -y < z := by
    rw [eventually_all_finset]
    intro z _
    filter_upwards [eventually_ge_atTop z,eventually_gt_atTop (-z)] with y b e
    exact ⟨b,by linarith⟩
  obtain ⟨y,⟨d,e⟩,⟨a,b⟩,w⟩ := ((infinity hp).and ((negativeInfinity hp).and g)).exists
  have m := (sweep hp h).apply_eq_of_preconnectedSpace y (-y)
  have v : ∑ z ∈ s, step p y z = ∑ z ∈ s, rise p z :=
    Finset.sum_congr rfl fun z hz => if_pos (w z hz).1
  have u : ∑ z ∈ s, step p (-y) z = 0 :=
    Finset.sum_eq_zero fun z hz => if_neg (not_le.mpr (w z hz).2)
  rw [correct,correct,v,u,(outside e).1,(outside b).1,d,a] at m
  unfold descent;linarith

end SU8.SignTable
