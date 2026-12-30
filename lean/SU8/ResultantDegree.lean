import SU8.Elimination

/-! Weighted bounds of Appendix C.2 in the variable z. A zero
coefficient or cancellation can only reduce the degree. -/
open Polynomial Finset Matrix SU8.Elimination
noncomputable section
namespace SU8.ResultantDegree
variable {K : Type} [CommRing K] {d e h k w : ℕ}
set_option maxHeartbeats 900000

def weighted (d h w : ℕ) (f : ℕ → K[X]) := ∀ i, i ≤ d → (f i).natDegree ≤ h+w*i

def charge (d e h k w : ℕ) (i : Fin (e+d)) := if i.val < e then h else k+w*e

theorem total_charge (d e h k w : ℕ) : ∑ i, charge d e h k w i = e*h+d*(k+w*e) := by
  rw [Fin.sum_univ_add]
  simp [charge,Fin.isLt]

theorem entry_degree {f g : ℕ → K[X]} (hw : w = 0 ∨ w = 1)
    (hf : weighted d h w f) (hg : weighted e k w g)
    (i j : Fin (e+d)) (hh : syl d e f g i j ≠ 0) :
    (syl d e f g i j).natDegree + w*i.val ≤ charge d e h k w i + w*j.val := by
  simp only [syl,of_apply,SU8.Elimination.row,charge] at hh ⊢
  split_ifs at hh ⊢ <;> try contradiction
  · have := hf (j.val-i.val) (by omega)
    rcases hw with rfl|rfl <;> simp only [zero_mul,one_mul] at this ⊢ <;> omega
  · have := hg (j.val-(i.val-e)) (by omega)
    rcases hw with rfl|rfl <;> simp only [zero_mul,one_mul] at this ⊢ <;> omega

theorem projection_degree {f g : ℕ → K[X]} (hw : w = 0 ∨ w = 1)
    (hf : weighted d h w f) (hg : weighted e k w g) :
    (syl d e f g).det.natDegree ≤ e*h+d*(k+w*e) := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h0 : (↑(↑(Equiv.Perm.sign σ) : ℤ) : K[X]) = C (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) :=
    (map_intCast _ _).symm
  rw [h0]
  apply le_trans (natDegree_C_mul_le _ _)
  by_cases hh : ∀ i, syl d e f g (σ i) i ≠ 0
  · apply le_trans (natDegree_prod_le _ _)
    have hb := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => entry_degree hw hf hg (σ i) i (hh i))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => w*i.val),
      Equiv.sum_comp σ (charge d e h k w),total_charge] at hb
    exact Nat.le_of_add_le_add_right hb
  · push_neg at hh
    obtain ⟨i,hi⟩ := hh
    rw [prod_eq_zero (f := fun i => syl d e f g (σ i) i) (mem_univ i) hi,natDegree_zero]
    exact Nat.zero_le _

theorem cubic {f g : ℕ → K[X]} (hf : weighted 3 3 1 f) (hg : weighted e k 1 g) :
    (syl 3 e f g).det.natDegree ≤ 6*e+3*k := by
  exact (projection_degree (Or.inr rfl) hf hg).trans (le_of_eq (by ring))

theorem quartic {f g : ℕ → K[X]} (hf : weighted 4 2 0 f) (hg : weighted 4 1 0 g) :
    (syl 4 4 f g).det.natDegree ≤ 12 :=
  projection_degree (Or.inl rfl) hf hg

end SU8.ResultantDegree
