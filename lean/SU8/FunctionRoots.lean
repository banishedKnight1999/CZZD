import SU8.DegreeStage
import Mathlib.Algebra.Polynomial.Reverse

/-! Conversion in both directions between dependence over the fast
coefficient ring and a nonzero integer polynomial for every input.
Reversal handles a varying multiplicity of the zero root. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

theorem Dependency.ratio (h : Z S z) (g : Z S w) (e : ∀ i x, w i x ≠ 0) :
    Dependency S (fun i x => (z i x:ℝ)/(w i x:ℝ)) := by
  refine scaled_rational (Integers S) ⟨z,h⟩ ⟨w,g⟩ (unit_of e) ?_
  funext i x
  exact mul_div_cancel₀ _ (by exact_mod_cast e i x : (w i x:ℝ) ≠ 0)

theorem Dependency.monic {n : ℕ} (a : Fin n → Values S)
    (h : ∀ j, Dependency S (a j))
    (e : ∀ i x, (∑ j, a j i x * r i x ^ (j:ℕ)) + r i x ^ n = 0) :
    Dependency S r := by
  by_cases t : Nonempty (Σ i, S.In i)
  · letI := Circuit.nontrivial t
    apply scaled_choice a h
    funext i x
    simpa only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply] using e i x
  · rw [vacant t r];exact Dependency.zero S

theorem Poly.fixed_root (h : Poly S p) {n : ℕ}
    (u : ∀ i x, (p i x).natDegree = n) (v : ∀ i x, p i x ≠ 0)
    (g : ∀ i x, value (p i x) (r i x) = 0) : Dependency S r := by
  have lead (i : S.Shape) (x : S.In i) : (p i x).coeff n ≠ 0 := by
    rw [← u i x];exact leadingCoeff_ne_zero.mpr (v i x)
  let a : Fin n → Values S := fun j i x => ((p i x).coeff j.val:ℝ)/(p i x).coeff n
  apply Dependency.monic a (fun j => Dependency.ratio (h.coeff j.val) (h.coeff n) lead)
  intro i x
  have t := g i x
  rw [value,eval₂_eq_sum_range,u i x,Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range] at t
  have l : ((p i x).coeff n:ℝ) ≠ 0 := by exact_mod_cast lead i x
  apply (mul_eq_zero.mp (show ((p i x).coeff n:ℝ)*_ = 0 from ?_)).resolve_left l
  rw [mul_add,Finset.mul_sum]
  simp only [a,← mul_assoc,mul_div_cancel₀ _ l]
  exact t

theorem Poly.root (h : Poly S p) (v : ∀ i x, p i x ≠ 0)
    (g : ∀ i x, value (p i x) (r i x) = 0) : Dependency S r := by
  obtain ⟨n,d⟩ := h.degree
  have f := fun i x => padding (p i x) (d i x) (v i x) (g i x)
  exact (h.pad n).fixed_root (fun i x => (f i x).1)
    (fun i x => (f i x).2.1) (fun i x => (f i x).2.2)

theorem Poly.reverse (h : Poly S p) {n : ℕ} (e : ∀ i x, (p i x).natDegree = n) :
    Poly S (fun i x => (p i x).reverse) :=
  ⟨⟨n,fun i x => (reverse_natDegree_le _).trans_eq (e i x)⟩,fun j =>
    (h.coeff (revAt n j)).congr fun i x => by rw [coeff_reverse,e i x]⟩

theorem Dependency.inv (h : Dependency S r) : Dependency S (fun i x => (r i x)⁻¹) := by
  obtain ⟨p,b,v,g⟩ := h.polynomial
  obtain ⟨n,d⟩ := b.degree
  have f := fun i x => padding (p i x) (d i x) (v i x) (g i x)
  apply ((b.pad n).reverse (n:=n) (fun i x => (f i x).1)).shift.root
  · intro i x;exact mul_ne_zero X_ne_zero (mt reverse_eq_zero.mp (f i x).2.1)
  intro i x
  rw [value,eval₂_mul,eval₂_X]
  by_cases a : r i x = 0
  · simp [a]
  letI := invertibleOfNonzero a
  have y := (eval₂_reverse_eq_zero_iff (Int.castRingHom ℝ) (r i x) _).mpr (f i x).2.2
  rw [invOf_eq_inv] at y
  rw [y,mul_zero]

end SU8.Circuit
