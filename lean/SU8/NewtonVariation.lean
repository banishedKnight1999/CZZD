import SU8.NewtonInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Relative variation on a monotone interval. The denominator
is the distance to the left endpoint, not the root separation. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 850000

def rate (n : ℕ) := (estimate n).choose

theorem rate_pos (n : ℕ) : 1 ≤ rate n := (estimate n).choose_spec.1

variable {n : ℕ} {p : ℝ[X]} {a b x u : ℝ}

theorem linear_domain (ha : a < x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    x-(x-a)*t ∈ Icc a x := by
  exact ⟨by nlinarith [ht.2],sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha.le) ht.1)⟩

theorem relative (hd : p.natDegree ≤ n) (h : a < x)
    (ha : 0 ≤ eval x p) (hs : ∀ y ∈ Icc a x, |eval y p| ≤ eval x p)
    (hu : u ∈ Icc a x) :
    (eval x p-eval u p)*(x-a) ≤ (rate n:ℝ)*eval x p*(x-u) := by
  let q := p.comp (C x - C (x-a)*X)
  have hn : q.natDegree ≤ n := by
    have l : (C x - C (x-a)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) (natDegree_mul_le.trans (by simp))
    rw [show q = p.comp (C x - C (x-a)*X) from rfl,natDegree_comp]
    exact (Nat.mul_le_mul hd l).trans (Nat.mul_one _).le
  have he (t : ℝ) : eval t q = eval (x-(x-a)*t) p := by
    rw [show q = p.comp (C x - C (x-a)*X) from rfl,eval_comp,eval_sub,eval_mul,eval_C,eval_C,eval_X]
  have hw : 0 < x-a := sub_pos.mpr h
  have ht : (x-u)/(x-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hu.2) hw.le,
      (div_le_one hw).mpr (sub_le_sub_left hu.1 _)⟩
  have hg := (estimate n).choose_spec.2 q hn _ ha (fun i hi => by
    rw [he];exact hs _ (linear_domain h (node_bounds hi))) _ ht
  rw [he,he,mul_div_cancel₀ _ hw.ne',sub_sub_cancel,mul_zero,sub_zero,abs_sub_comm,
    ← mul_div_assoc,le_div_iff₀ hw] at hg
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hw.le).trans hg

end SU8.Newton
