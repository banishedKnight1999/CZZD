import SU8.BranchFiber

/-! Analytic square roots with specified leading sign. A zero of
order two has a square root with zero constant coefficient. -/
open Polynomial SU8.BranchSeries
noncomputable section
namespace SU8.LocalSeries
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

theorem unit {x : S} (h : at0 x ≠ 0) : IsUnit x :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem square {x : S} {a : ℂ} (ha : a^2 = at0 x) (hx : at0 x ≠ 0) :
    ∃ r : S, at0 r = a ∧ r^2 = x := by
  have ne : a ≠ 0 := fun h => hx (by rw [← ha,h];norm_num)
  let f : S[X] := X^2-C x
  have hm : f.map at0 = X^2-C (at0 x) := by
    unfold f
    rw [Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C]
  have e : eval a (f.map at0) = 0 := by simp [hm,ha]
  have k : eval a (derivative (f.map at0)) ≠ 0 := by
    simp [hm,derivative_X_pow,ne]
  obtain ⟨r,h₀,hr⟩ := implicit_root f e k
  exact ⟨r,h₀,by simpa [f,sub_eq_zero] using hr⟩

theorem square_unit {x : S} (hx : at0 x ≠ 0) : ∃ r : S, at0 r ≠ 0 ∧ r^2 = x := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (at0 x) zero_lt_two
  obtain ⟨r,h,e⟩ := square ha hx
  exact ⟨r,by intro k;rw [← ha,← h,k] at hx;norm_num at hx,e⟩

theorem zero_square {x : S} (h : PowerSeries.order x = ↑(2:ℕ)) :
    ∃ r : S, at0 r = 0 ∧ r^2 = x := by
  have d : t^2 ∣ x := PowerSeries.X_pow_dvd_iff.mpr (fun i hi =>
    PowerSeries.coeff_of_lt_order _ (h.symm ▸ ENat.coe_lt_coe.mpr hi))
  obtain ⟨y,rfl⟩ := d
  have hy : at0 y ≠ 0 := by
    intro w
    have d : t^3 ∣ t^2*y := by
      rw [show (3:ℕ) = 2+1 from rfl,pow_succ]
      exact mul_dvd_mul dvd_rfl (PowerSeries.X_dvd_iff.mpr w)
    have bad := order_dvd d
    rw [h] at bad
    exact (by decide : ¬ (3:ℕ) ≤ 2) (ENat.coe_le_coe.mp bad)
  obtain ⟨s,_,hs⟩ := square_unit hy
  exact ⟨t*s,by simp [t],by rw [mul_pow,hs]⟩

end SU8.LocalSeries
