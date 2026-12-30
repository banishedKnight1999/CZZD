import SU8.SeriesOrders
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Formal implicit functions at a simple root. Successive corrections
retain all previously computed coefficients. The diagonal series
is an exact fixed point without a convergence assumption. -/
open PowerSeries SU8.BranchSeries
noncomputable section
namespace SU8.LocalSeries
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

def step (f : S → S) (z : ℂ) : ℕ → S
  | 0 => c z
  | n+1 => f (step f z n)

def limitSeries (f : S → S) (z : ℂ) := PowerSeries.mk fun n => coeff ℂ n (step f z n)

structure Contract (f : S → S) (z : ℂ) : Prop where
  constant : ∀ x, at0 x = z → at0 (f x) = z
  stepUp : ∀ x y, at0 x = z → at0 y = z → ∀ n : ℕ,
    t^n ∣ x-y → t^(n+1) ∣ f x-f y

variable {f : S → S} {z : ℂ}

theorem Contract.residue (h : Contract f z) (i : ℕ) : at0 (step f z i) = z := by
  induction i with
  | zero => rw [step,constantCoeff_C]
  | succ i ih => rw [step];exact h.constant _ ih

theorem Contract.increment (h : Contract f z) (i : ℕ) :
    t^(i+1) ∣ step f z (i+1) - step f z i := by
  induction i with
  | zero => rw [pow_one,X_dvd_iff,map_sub,h.residue,h.residue,sub_self]
  | succ i ih =>
    change t^(i+1+1) ∣ f (step f z (i+1)) - f (step f z i)
    exact h.stepUp _ _ (h.residue _) (h.residue _) _ ih

theorem Contract.stable (h : Contract f z) (i j : ℕ) (hij : i ≤ j) :
    t^(i+1) ∣ step f z j - step f z i := by
  induction j, hij using Nat.le_induction with
  | base => rw [sub_self];exact dvd_zero _
  | succ j le ih =>
    have w := dvd_trans (pow_dvd_pow t (Nat.succ_le_succ le)) (h.increment j)
    simpa only [sub_add_sub_cancel] using dvd_add w ih

theorem Contract.agree (h : Contract f z) (j : ℕ) :
    t^(j+1) ∣ limitSeries f z - step f z j := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,limitSeries,coeff_mk]
  have e := X_pow_dvd_iff.mp (h.stable i j (by omega)) i (by omega)
  rw [map_sub] at e
  exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm

theorem initial (f : S → S) (z : ℂ) : at0 (limitSeries f z) = z := by
  rw [← coeff_zero_eq_constantCoeff_apply,limitSeries,coeff_mk,step,
    coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem Contract.fixed (h : Contract f z) : f (limitSeries f z) = limitSeries f z := by
  apply PowerSeries.ext
  intro i
  have h₁ := h.stepUp _ _ (initial f z) (h.residue i) _ (h.agree i)
  have h₂ := h.agree (i+1)
  rw [step] at h₂
  have d := X_pow_dvd_iff.mp (dvd_sub h₁ h₂) i (by omega)
  simp only [map_sub,sub_sub_sub_cancel_right,sub_eq_zero] at d
  exact d

end SU8.LocalSeries
