import SU8.NewtonVariation

/-! On an increasing convex piece the tangent meets the horizontal
axis between the root and the upper endpoint. The relative variation
bound gives a quadratic error estimate with a degree-only constant. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 1050000

structure Piece (p : ℝ[X]) (a b r : ℝ) : Prop where
  left : a < r
  right : r ≤ b
  zero : eval r p = 0
  positive : ∀ y ∈ Icc a b, 0 < eval y (derivative p)
  increasing : MonotoneOn (fun y => eval y (derivative p)) (Icc a b)

def tangent (p : ℝ[X]) (x : ℝ) := x - eval x p / eval x (derivative p)

variable {n : ℕ} {p : ℝ[X]} {a b x u r : ℝ}

theorem slope (p : ℝ[X]) (h : r < x) :
    ∃ u ∈ Ioo r x, eval u (derivative p)*(x-r) = eval x p - eval r p := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (fun y => eval y p)
    (fun y => eval y (derivative p)) h
    ((continuous_iff_continuousAt.mpr (fun y => (p.hasDerivAt y).continuousAt)).continuousOn)
    (fun y _ => p.hasDerivAt y)
  exact ⟨u,hu,(eq_div_iff (sub_pos.mpr h).ne').mp e⟩

theorem Piece.strict (h : Piece p a b r) :
    StrictMonoOn (fun x => eval x p) (Icc a b) := by
  intro x hx y hy lt
  obtain ⟨u,hu,e⟩ := slope p lt
  have h₁ := h.positive u ⟨hx.1.trans hu.1.le,hu.2.le.trans hy.2⟩
  exact sub_pos.mp (e ▸ mul_pos h₁ (sub_pos.mpr lt) : 0 < eval y p - eval x p)

theorem Piece.quadratic (h : Piece p a b r) (hd : p.natDegree ≤ n) (hx : x ∈ Icc r b) :
    tangent p x ∈ Icc r x ∧ (tangent p x-r)*(r-a) ≤ (rate n:ℝ)*(x-r)^2 := by
  rcases hx.1.eq_or_lt with eq|lt
  · subst x
    simp [tangent,h.zero]
  have hax : a < x := h.left.trans lt
  have dx := h.positive x ⟨hax.le,hx.2⟩
  have fx : 0 < eval x p := h.zero ▸ h.strict ⟨h.left.le,h.right⟩ ⟨hax.le,hx.2⟩ lt
  obtain ⟨u,hu,e⟩ := slope p lt
  rw [h.zero,sub_zero] at e
  have hu' : u ∈ Icc a x := ⟨(h.left.trans hu.1).le,hu.2.le⟩
  have hm (y : ℝ) (hy : y ∈ Icc a x) : eval y (derivative p) ≤ eval x (derivative p) :=
    h.increasing ⟨hy.1,hy.2.trans hx.2⟩ ⟨hax.le,hx.2⟩ hy.2
  have step : (tangent p x-r)*eval x (derivative p) =
      (eval x (derivative p)-eval u (derivative p))*(x-r) := by
    rw [tangent,sub_right_comm,sub_mul,div_mul_cancel₀ _ dx.ne',← e];ring
  have hl : r ≤ tangent p x := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ dx
    rw [step]
    exact mul_nonneg (sub_nonneg.mpr (hm u hu')) (sub_nonneg.mpr lt.le)
  refine ⟨⟨hl,sub_le_self _ (div_nonneg fx.le dx.le)⟩,?_⟩
  have m := relative ((natDegree_derivative_le p).trans (Nat.sub_le _ _) |>.trans hd)
    hax dx.le (fun y hy => by
      rw [abs_of_pos (h.positive y ⟨hy.1,hy.2.trans hx.2⟩)];exact hm y hy) hu'
  apply le_of_mul_le_mul_right _ dx
  exact calc
    _ ≤ (tangent p x-r)*(x-a)*eval x (derivative p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right lt.le a) (sub_nonneg.mpr hl)) dx.le
    _ = (eval x (derivative p) - eval u (derivative p))*(x-a)*(x-r) := by
      rw [mul_right_comm,step,mul_right_comm]
    _ ≤ (rate n:ℝ)*eval x (derivative p)*(x-r)*(x-r) :=
      mul_le_mul_of_nonneg_right
        (m.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hu.1.le _) (by positivity)))
        (sub_nonneg.mpr lt.le)
    _ = _ := by ring

end SU8.Newton
