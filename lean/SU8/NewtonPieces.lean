import SU8.NewtonInteger

/-! Derivative and second derivative cuts suffice for the Newton
intervals. Both the input direction and the overall sign can be
reversed with integer coefficients. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 950000

def Away (p : ℝ[X]) (a b : ℝ) := ∀ x ∈ Icc a b, eval x p ≠ 0

variable {p : ℝ[X]} {a b r : ℝ}

theorem Away.sign (h : Away p a b) :
    (∀ x ∈ Icc a b, 0 < eval x p) ∨ (∀ x ∈ Icc a b, eval x p < 0) := by
  by_contra! bad
  obtain ⟨⟨x,hx,l⟩,y,hy,r⟩ := bad
  have c : Continuous (fun t => eval t p) :=
    continuous_iff_continuousAt.mpr (fun t => (p.hasDerivAt t).continuousAt)
  obtain ⟨z,hz,hv⟩ := isPreconnected_Icc.intermediate_value hx hy c.continuousOn
    (show (0:ℝ) ∈ Icc (eval x p) (eval y p) from ⟨l,r⟩)
  exact h z hz hv

theorem curvature (h : derivative (derivative p) = 0 ∨ Away (derivative (derivative p)) a b) :
    (∀ x ∈ Icc a b, 0 ≤ eval x (derivative (derivative p))) ∨
    (∀ x ∈ Icc a b, eval x (derivative (derivative p)) ≤ 0) := by
  rcases h with e|e
  · left;intro x _;simp [e]
  rcases e.sign with u|u
  · exact Or.inl (fun x hx => (u x hx).le)
  · exact Or.inr (fun x hx => (u x hx).le)

theorem piece_of_convex (ha : a < r) (hb : r ≤ b) (hz : eval r p = 0)
    (hp : ∀ x ∈ Icc a b, 0 < eval x (derivative p))
    (hq : ∀ x ∈ Icc a b, 0 ≤ eval x (derivative (derivative p))) : Piece p a b r := by
  refine ⟨ha,hb,hz,hp,?_⟩
  intro x hx y hy le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨u,hu,e⟩ := slope (derivative p) lt
  apply sub_nonneg.mp
  rw [← e]
  exact mul_nonneg (hq _ ⟨hx.1.trans hu.1.le,hu.2.le.trans hy.2⟩) (sub_nonneg.mpr lt.le)

def flip (p : ℤ[X]) := -(p.comp (-X))

theorem flip_degree (p : ℤ[X]) : (flip p).natDegree = p.natDegree := by
  simp [flip,natDegree_comp]

theorem flip_real (p : ℤ[X]) : liftZ (flip p) = -((liftZ p).comp (-X)) := by
  simp [flip,liftZ,map_comp]

theorem flip_first (p : ℤ[X]) : derivative (liftZ (flip p)) =
    (derivative (liftZ p)).comp (-X) := by
  rw [flip_real,derivative_neg,derivative_comp,derivative_neg,derivative_X];simp

theorem flip_second (p : ℤ[X]) : derivative (derivative (liftZ (flip p))) =
    -((derivative (derivative (liftZ p))).comp (-X)) := by
  rw [flip_first,derivative_comp,derivative_neg,derivative_X];simp

theorem reflected {p : ℤ[X]} (ha : a ≤ r) (hb : r < b) (hz : eval r (liftZ p) = 0)
    (hp : ∀ x ∈ Icc a b, 0 < eval x (derivative (liftZ p)))
    (hq : ∀ x ∈ Icc a b, eval x (derivative (derivative (liftZ p))) ≤ 0) :
    Piece (liftZ (flip p)) (-b) (-a) (-r) := by
  have h (x : ℝ) (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b :=
    ⟨le_neg.mpr hx.2,neg_le.mpr hx.1⟩
  refine piece_of_convex (neg_lt_neg hb) (neg_le_neg ha) ?_ ?_ ?_
  · rw [flip_real,eval_neg,eval_comp,eval_neg,eval_X,neg_neg,hz,neg_zero]
  · intro x hx
    rw [flip_first,eval_comp,eval_neg,eval_X]
    exact hp _ (h x hx)
  · intro x hx
    rw [flip_second,eval_neg,eval_comp,eval_neg,eval_X]
    exact neg_nonneg.mpr (hq _ (h x hx))

end SU8.Newton
