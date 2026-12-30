import SU8.EndpointPolynomial

/-! Extend the chart equations to the coordinate axes. At a passing
point q is strictly positive. It stays positive along a short path
of finite charts, where both radical evaluations are available. -/
open Polynomial Finset SU8.Elimination SU8.PaperTests Filter Topology
noncomputable section
namespace SU8.EndpointPolynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500

def hom (d : ℕ) (f : Coeff) (t a b : ℝ) :=
  ∑ j ∈ range (d+1), eval t (f j) * b^j * a^(d-j)

def path (d : ℕ) (f : Coeff) (t : ℝ) (z : Option ℝ) (s : ℝ) :=
  hom d f (t+s) (z.elim 0 (fun _ => 1)+s) (z.getD 1)

theorem at_zero (d : ℕ) (f : Coeff) (t : ℝ) (z : Option ℝ) :
    path d f t z 0 = atLine d (specialize f t) z := by
  cases z with
  | some x => simp [path,hom,atLine,specialize]
  | none =>
    simp only [path,add_zero,Option.elim_none,Option.getD_none]
    rw [hom,sum_eq_single d]
    · simp [specialize,atLine]
    · intro i hi he
      have e : d-i ≠ 0 := by have := mem_range.mp hi;omega
      simp [zero_pow e]
    · simp

theorem finite_hom (d : ℕ) (f : Coeff) (t b : ℝ) {a : ℝ} (ha : a ≠ 0) :
    hom d f t a b = a^d * atLine d (specialize f t) (some (b/a)) := by
  rw [hom,atLine,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : a^(d-i)*a^i = a^d := by rw [← pow_add,Nat.sub_add_cancel le]
  rw [specialize,div_pow,← e]
  field_simp
  ring

theorem continuous_path (d : ℕ) (f : Coeff) (t : ℝ) (z : Option ℝ) :
    Continuous (path d f t z) := by
  unfold path hom
  refine continuous_finset_sum _ fun i _ => ?_
  exact (((f i).continuous.comp (continuous_const.add continuous_id)).mul continuous_const).mul
    ((continuous_const.add continuous_id).pow _)

theorem closure {d : ℕ} {b q f : Coeff} {A : ℝ} {G : ℝ → ℝ}
    (hc : Continuous G)
    (he : ∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < atLine 4 (specialize q t) (some x) →
      A * atLine d (specialize b t) (some x) = G t * atLine d (specialize f t) (some x))
    {t : ℝ} (ht : 0 ≤ t) {z : Option ℝ} (hq : 0 < atLine 4 (specialize q t) z) :
    A * atLine d (specialize b t) z = G t * atLine d (specialize f t) z := by
  have h₁ : Continuous (fun s => A * path d b t z s) :=
    continuous_const.mul (continuous_path _ _ _ _)
  have h₂ : Continuous (fun s => G (t+s) * path d f t z s) :=
    (hc.comp (continuous_const.add continuous_id)).mul (continuous_path _ _ _ _)
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < path 4 q t z s :=
    (continuous_path 4 q t z).continuousWithinAt.eventually
      (lt_mem_nhds (by rw [at_zero];exact hq))
  have heq : (fun s => A * path d b t z s) =ᶠ[𝓝[>] (0:ℝ)]
      (fun s => G (t+s) * path d f t z s) := by
    filter_upwards [hp,self_mem_nhdsWithin] with s hs hs'
    change 0 < s at hs'
    have ha : 0 < z.elim (0:ℝ) (fun _ => 1) + s := by cases z <;> simp <;> linarith
    rw [path,finite_hom _ _ _ _ ha.ne',mul_pos_iff_of_pos_left (pow_pos ha 4)] at hs
    simp only [path,finite_hom _ _ _ _ ha.ne']
    rw [mul_left_comm A,he _ (add_pos_of_nonneg_of_pos ht hs') _ hs,mul_left_comm (G _)]
  have H := tendsto_nhds_unique_of_eventuallyEq
    (h₁.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (h₂.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) heq
  simpa only [at_zero,add_zero] using H

end SU8.EndpointPolynomial
