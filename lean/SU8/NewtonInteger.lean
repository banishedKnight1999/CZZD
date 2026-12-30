import SU8.NewtonStep
import Mathlib.Data.Nat.Log

/-! An integer Newton step rounds the tangent up. The bounds in
step keep all iterates small even on intervals that will later be
discarded by the residual test. -/
open Polynomial Set
namespace SU8.Newton
set_option maxHeartbeats 950000

noncomputable section

def step (p : ℤ[X]) (a x : ℤ) :=
  max a (min x (x - eval x p / eval x (derivative p)))

def iterate (p : ℤ[X]) (a x : ℤ) : ℕ → ℤ
  | 0 => x
  | j+1 => step p a (iterate p a x j)

theorem bounded (p : ℤ[X]) {a x : ℤ} (h : a ≤ x) (j : ℕ) :
    iterate p a x j ∈ Icc a x := by
  induction j with
  | zero => exact ⟨h,le_rfl⟩
  | succ j ih =>
    rw [iterate,step]
    exact ⟨le_max_left _ _,max_le h ((min_le_left _ _).trans ih.2)⟩

def liftZ (p : ℤ[X]) := p.map (Int.castRingHom ℝ)

theorem at_int (p : ℤ[X]) (x : ℤ) :
    eval (x:ℝ) (liftZ p) = ((eval x p : ℤ):ℝ) := by
  rw [liftZ,eval_intCast_map,Int.cast_id]
  rfl

theorem degree (p : ℤ[X]) : (liftZ p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (f:=Int.castRingHom ℝ) (Int.cast_injective (α:=ℝ)) p

theorem diff (p : ℤ[X]) : derivative (liftZ p) = liftZ (derivative p) :=
  derivative_map _ _

theorem quotient (m : ℤ) {d : ℤ} (hd : 0 < d) :
    ((m/d:ℤ):ℝ) ≤ (m:ℝ)/d ∧ (m:ℝ)/d < ((m/d:ℤ):ℝ) + 1 := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ h,div_lt_iff₀ h]
  exact ⟨by exact_mod_cast Int.ediv_mul_le m hd.ne',
    by exact_mod_cast Int.lt_ediv_add_one_mul_self m hd⟩

variable {n : ℕ} {p : ℤ[X]} {a b x : ℤ} {r : ℝ}

theorem rounded (h : Piece (liftZ p) a b r) (hd : p.natDegree ≤ n)
    (hx : (x:ℝ) ∈ Icc r (b:ℝ)) :
    (step p a x:ℝ) ∈ Icc r (x:ℝ) ∧
    ((step p a x:ℝ)-r-1)*(r-a) ≤ (rate n:ℝ)*((x:ℝ)-r)^2 := by
  obtain ⟨ht,he⟩ := h.quadratic ((degree p).le.trans hd) hx
  have g := h.positive x ⟨h.left.le.trans hx.1,hx.2⟩
  rw [diff,at_int] at g
  have u := quotient (eval x p) (d:=eval x (derivative p)) (by exact_mod_cast g)
  have hl : tangent (liftZ p) x ≤ ((x-eval x p / eval x (derivative p) : ℤ):ℝ) := by
    rw [tangent,diff,at_int,at_int,Int.cast_sub]
    exact sub_le_sub_left u.1 _
  have hu : ((x-eval x p / eval x (derivative p) : ℤ):ℝ) ≤ tangent (liftZ p) x + 1 := by
    rw [tangent,diff,at_int,at_int,Int.cast_sub]
    linarith [u.2]
  have e : (step p a x : ℝ) = min (x:ℝ) ((x-eval x p / eval x (derivative p) : ℤ):ℝ) := by
    rw [step,Int.cast_max,Int.cast_min,max_eq_right (le_min (h.left.le.trans hx.1)
      (h.left.le.trans (ht.1.trans hl)))]
  rw [e]
  refine ⟨⟨le_min hx.1 (ht.1.trans hl),min_le_left _ _⟩,?_⟩
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.left.le)
  rw [sub_right_comm]
  exact sub_le_sub_right (sub_le_iff_le_add.mpr ((min_le_right _ _).trans hu)) _

end
end SU8.Newton
