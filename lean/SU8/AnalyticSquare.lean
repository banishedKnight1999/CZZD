import SU8.AnalyticFiber

/-! A nonzero constant term permits either square-root sign. For a double zero,
remove two powers before taking the square root. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

theorem Expansion.first (h : Expansion x f) : deriv f 0 = PowerSeries.coeff ℂ 1 x := by
  have d : deriv f 0 = (series x).coeff 1 := (iff_expansion.mp h).hasDerivAt.deriv
  simpa only [series,FormalMultilinearSeries.coeff_ofScalars] using d

theorem Expansion.first_ne (h : Expansion x f) (ho : PowerSeries.order x = 1) :
    deriv f 0 ≠ 0 := by
  have hx : x ≠ 0 := by
    intro e
    rw [e,PowerSeries.order_zero] at ho
    exact (ENat.coe_lt_top 1).ne (by simpa using ho.symm)
  rw [h.first]
  simpa only [ho,ENat.toNat_one] using PowerSeries.coeff_order hx

theorem Expansion.unit_root (h : Expansion x f) (hn : at0 x ≠ 0) (hy : y^2 = x) :
    ∃ g, Expansion y g ∧ AnalyticAt ℂ g 0 ∧ g 0 = at0 y ∧
      (∀ᶠ v in 𝓝 0, g v ^ 2 = f v) := by
  let F := fun v : Plane => v.2^2 - f v.1
  have eq : at0 y ^ 2 = f 0 := by rw [← map_pow,hy,h.start]
  have ha : at0 y ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),← h.start] at eq
    exact hn eq.symm
  have k : AnalyticAt ℂ (fun v : Plane => f v.1) (0,at0 y) :=
    h.analytic.comp (f := Prod.fst) analyticAt_fst
  have hs : AnalyticAt ℂ (fun v : Plane => v.2) (0,at0 y) := analyticAt_snd
  have ht : AnalyticAt ℂ F (0,at0 y) := (hs.fun_pow 2).fun_sub k
  have hd : HasDerivAt (fun u => F (0,u)) (2*at0 y) (at0 y) := by
    simpa [F] using ((hasDerivAt_id' (at0 y)).pow 2).sub_const (f 0)
  obtain ⟨g,hg,eg,hv⟩ := solve ht (sub_eq_zero.mpr eq) hd (mul_ne_zero two_ne_zero ha)
  obtain ⟨w,hw⟩ := expansion hg
  have h₂ : ∀ᶠ v in 𝓝 0, g v ^ 2 = f v := hv.mono fun _ e => sub_eq_zero.mp e
  have e : w = y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((hw.pow 2).unique h h₂).trans hy.symm) with h₁|h₁
    · exact h₁
    have bad := hw.start.trans eg
    rw [h₁,map_neg] at bad
    exact False.elim (ha (by linear_combination -bad / 2))
  exact ⟨g,e ▸ hw,hg,eg,h₂⟩

theorem Expansion.double_root (h : Expansion x f) (ho : PowerSeries.order x = ↑(2:ℕ))
    (hy : y^2 = x) :
    ∃ g, Expansion y g ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, g v ^ 2 = f v) := by
  have e : PowerSeries.order y = 1 := by
    have hne : y ≠ 0 := by
      intro hy₀
      rw [← hy,hy₀,zero_pow (by decide : (2:ℕ) ≠ 0),PowerSeries.order_zero] at ho
      exact (ENat.coe_lt_top 2).ne ho.symm
    have hfin := (PowerSeries.order_finite_iff_ne_zero.mpr hne).ne
    rw [← hy,sq,PowerSeries.order_mul,← ENat.coe_toNat hfin,← ENat.coe_add] at ho
    have k := ENat.coe_inj.mp ho
    rw [← ENat.coe_toNat hfin,show (PowerSeries.order y).toNat = 1 by omega,Nat.cast_one]
  have h₀ : at0 y = 0 :=
    Classical.byContradiction fun hn => (zero_ne_one : (0:ℕ∞) ≠ 1) ((unit_order hn).symm.trans e)
  obtain ⟨q,rfl⟩ := PowerSeries.X_dvd_iff.mpr h₀
  have hq : at0 q ≠ 0 := by
    intro k
    have t₂ : t^2 ∣ t*q := by rw [sq]; exact mul_dvd_mul dvd_rfl (PowerSeries.X_dvd_iff.mpr k)
    have le := order_dvd t₂
    rw [e] at le
    norm_num at le
  have hx : Expansion (t*(t*(q^2))) f := by rw [← mul_assoc,← sq,← mul_pow];exact hy.symm ▸ h
  have hn : at0 (q^2) ≠ 0 := by rw [map_pow];exact pow_ne_zero 2 hq
  obtain ⟨g,hg,_⟩ := hx.divide.divide.unit_root hn (y := q) rfl
  have hv := variable_t.mul hg
  refine ⟨_,hv,hv.analytic,by simp,?_⟩
  exact (hv.pow 2).equal (hy.symm ▸ h)

end SU8.Holomorphic
