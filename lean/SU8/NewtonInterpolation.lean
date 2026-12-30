import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! On a unit interval a fixed number of values controls variation
of any bounded-degree polynomial. The interpolation constant will
be used only to set the number of initial bisections. -/
open Polynomial Finset
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 900000

def node (n i : ℕ) : ℝ := i / ((n:ℝ)+1)

theorem distinct (n : ℕ) : Set.InjOn (node n) ↑(range (n+1)) := by
  intro i _ j _ h
  rw [node,node,div_left_inj' (by positivity)] at h
  exact_mod_cast h

theorem node_bounds {n i : ℕ} (hi : i ∈ range (n+1)) :
    0 ≤ node n i ∧ node n i ≤ 1 := by
  have h : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  unfold node
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem variation (p : ℝ[X]) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, |eval t p - eval 0 p| ≤ b*t := by
  obtain ⟨b,h⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun t => |eval t p.divX|) (Set.Icc (0:ℝ) 1) from
      (continuous_iff_continuousAt.mpr fun x => (p.divX.hasDerivAt x).continuousAt).abs.continuousOn)
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |eval t p.divX| ≤ b := h ⟨t,ht,rfl⟩
  refine ⟨b,(abs_nonneg _).trans (hv 0 ⟨le_rfl,zero_le_one⟩),?_⟩
  intro t ht
  have e : eval t p - eval 0 p = eval t p.divX * t := by
    have a := congrArg (eval t) (divX_mul_X_add p)
    have c := congrArg (eval 0) (divX_mul_X_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C,mul_zero,zero_add] at a c
    rw [← a,← c,add_sub_cancel_right]
  rw [e,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (hv t ht) ht.1

def basis (n i : ℕ) := Lagrange.basis (range (n+1)) (node n) i

theorem estimate (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (p : ℝ[X]), p.natDegree ≤ n → ∀ M : ℝ, 0 ≤ M →
      (∀ i ∈ range (n+1), |eval (node n i) p| ≤ M) →
      ∀ t ∈ Set.Icc (0:ℝ) 1, |eval t p - eval 0 p| ≤ (C:ℝ)*M*t := by
  choose b hb h using fun i => variation (basis n i)
  obtain ⟨C,hC⟩ := exists_nat_gt (∑ i ∈ range (n+1), b i)
  refine ⟨C+1,by omega,?_⟩
  intro p hp M hM hq t ht
  have hd : p.degree < ↑(range (n+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have e := Lagrange.eq_interpolate (distinct n) hd
  rw [Lagrange.interpolate_apply] at e
  have eq (x : ℝ) : eval x p = ∑ i ∈ range (n+1),
      eval (node n i) p * eval x (basis n i) := by
    have a := congrArg (eval x) e
    simpa only [eval_finset_sum,eval_mul,eval_C,basis] using a
  rw [eq t,eq 0,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), b i*M*t := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub,abs_mul,mul_comm (b i),mul_assoc]
      exact mul_le_mul (hq i hi) (h i t ht) (abs_nonneg _) hM
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      have f : (∑ i ∈ range (n+1), b i) ≤ ((C+1:ℕ):ℝ) := by push_cast;linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f hM) ht.1

end SU8.Newton
