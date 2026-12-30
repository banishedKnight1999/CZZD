import SU8.SignSweep
import SU8.LocalIndex

/-! A division step and reciprocity compute the real
Cauchy index. The convention here counts a full crossing twice. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
def cIndex (p q : ℝ[X]) := ∑ x ∈ p.roots.toFinset, pole p q x

theorem cIndex_zero (p : ℝ[X]) : cIndex p 0 = 0 := by simp [cIndex,pole]
theorem zero_cIndex (p : ℝ[X]) : cIndex 0 p = 0 := by simp [cIndex]

theorem remove (p q r : ℝ[X]) : cIndex p (q+p*r) = cIndex p q := by
  by_cases hp : p = 0
  · simp [hp]
  exact Finset.sum_congr rfl fun x _ => add_poly hp q r x

theorem subtract (p q r : ℝ[X]) : cIndex p (q-p*r) = cIndex p q := by
  simpa only [mul_neg,sub_eq_add_neg] using remove p q (-r)

theorem extend (hp : p ≠ 0) (q : ℝ[X]) {s : Finset ℝ} (h : p.roots.toFinset ⊆ s) :
    cIndex p q = ∑ x ∈ s, pole p q x := by
  apply Finset.sum_subset h
  intro x _ n
  exact vanish (fun e => n (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))) q

theorem reciprocity (p q : ℝ[X]) :
    cIndex p q + cIndex q p = descent (p*q) := by
  by_cases hp : p = 0
  · simp [hp,cIndex_zero,zero_cIndex,descent]
  by_cases hq : q = 0
  · simp [hq,cIndex_zero,zero_cIndex,descent]
  let s := p.roots.toFinset ∪ q.roots.toFinset
  have h (x : ℝ) (hx : (p*q).eval x = 0) : x ∈ s := by
    simp only [s,Finset.mem_union,Multiset.mem_toFinset,mem_roots hp,mem_roots hq,IsRoot.def]
    rw [eval_mul] at hx
    exact mul_eq_zero.mp hx
  rw [extend hp q (s:=s) Finset.subset_union_left,
    extend hq p (s:=s) Finset.subset_union_right,← Finset.sum_add_distrib,
    ← sweep_sum (mul_ne_zero hp hq) h]
  exact Finset.sum_congr rfl fun x _ => flip hp hq x

end SU8.SignTable
