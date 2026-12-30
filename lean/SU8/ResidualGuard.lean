import SU8.SpectrumDisks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A residual threshold certifies proximity to a complex root,
including at a repeated factor. No estimate on the derivative at
a root is required. -/
open Polynomial SU8.IsolationDisk SU8.RootFamily
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 950000

def residual (p : ℤ[X]) (x : ℂ) := ‖eval₂ (Int.castRingHom ℂ) x p‖
def complexPoly (p : ℤ[X]) := p.map (Int.castRingHom ℂ)

variable {p : ℤ[X]} {x : ℂ} {v : ℕ}

theorem has_root (hp : p ≠ 0) (z : ℂ) : z ∈ (complexPoly p).roots ↔ zeroAt p z := by
  rw [← in_spectrum hp,IsolationDisk.spectrum,Finset.mem_toList,Multiset.mem_toFinset]
  rfl

theorem size (p : ℤ[X]) : (complexPoly p).roots.card = p.natDegree :=
  (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans
    (natDegree_map_eq_of_injective (f:=Int.castRingHom ℂ) (Int.cast_injective (α:=ℂ)) p)

theorem factor (hp : p ≠ 0) (x : ℂ) :
    residual p x = |(p.leadingCoeff:ℝ)| *
      ‖((complexPoly p).roots.map (fun z => x-z)).prod‖ := by
  have ht : Int.castRingHom ℂ p.leadingCoeff ≠ 0 := by
    rw [Int.coe_castRingHom,Ne,Int.cast_eq_zero]
    exact leadingCoeff_ne_zero.mpr hp
  rw [residual,← eval_map,eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits _),
    norm_mul,leadingCoeff_map_of_leadingCoeff_ne_zero _ ht,Int.coe_castRingHom,Complex.norm_intCast]
  rfl

theorem lower_product (l : Multiset ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (hl : ∀ z ∈ l, δ ≤ dist x z) :
    δ^l.card ≤ ‖(l.map (fun z => x-z)).prod‖ := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ']
    exact mul_le_mul (by simpa [dist_eq_norm] using hl a (by simp))
      (ih (fun z hz => hl z (Multiset.mem_cons_of_mem hz))) (by positivity) (norm_nonneg _)

theorem upper_product (l : Multiset ℂ) {L : ℝ} (h : 0 ≤ L)
    (hl : ∀ z ∈ l, dist x z ≤ L) :
    ‖(l.map (fun z => x-z)).prod‖ ≤ L^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,pow_succ']
    exact mul_le_mul (by simpa [dist_eq_norm] using hl a (by simp))
      (ih (fun z hz => hl z (Multiset.mem_cons_of_mem hz))) (norm_nonneg _) h

theorem close (hp : p ≠ 0) {δ : ℝ} (hd : 0 ≤ δ)
    (hx : residual p x < δ ^ p.natDegree) :
    ∃ z, zeroAt p z ∧ dist x z < δ := by
  by_contra! bad
  have h : 1 ≤ |(p.leadingCoeff:ℝ)| :=
    by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  apply not_le.mpr hx
  rw [factor hp,← size p]
  exact (lower_product _ hd (fun z hz => bad z ((has_root hp z).mp hz))).trans
    (le_mul_of_one_le_left (norm_nonneg _) h)

theorem low (hp : p ≠ 0) (hs : small p v) {z : ℂ} (hz : zeroAt p z) {R : ℝ}
    (hr : 1 ≤ R) (h : ∀ t, zeroAt p t → dist x t ≤ R) :
    residual p x ≤ 2^v * (dist x z * R ^ p.natDegree) := by
  have ht : |(p.leadingCoeff:ℝ)| ≤ 2^v := by exact_mod_cast hs p.natDegree
  obtain ⟨l,e⟩ := Multiset.exists_cons_of_mem ((has_root hp z).mpr hz)
  have he := size p
  rw [e,Multiset.card_cons] at he
  rw [factor hp,e,Multiset.map_cons,Multiset.prod_cons,norm_mul,← dist_eq_norm]
  refine mul_le_mul ht (mul_le_mul_of_nonneg_left ?_ dist_nonneg) (by positivity) (by positivity)
  refine le_trans (upper_product l (by linarith : 0 ≤ R) ?_)
    (pow_le_pow_right₀ hr (by omega : l.card ≤ p.natDegree))
  intro t hs
  exact h _ ((has_root hp t).mp (by rw [e];simp [hs]))

end SU8.RootIsolation
