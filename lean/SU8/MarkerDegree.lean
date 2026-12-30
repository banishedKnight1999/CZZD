import SU8.SourceForms

/-! Bounds in z for the unsquared input data imply the weight
bound for the squared marker, including all degree drops. -/
open Polynomial Finset SU8.ResultantDegree SU8.IntegralResidual
noncomputable section
namespace SU8.SourceForms
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {h k d : ℕ}

def cost (h : ℕ) (p : (R[X])[X]) := ∀ i, (p.coeff i).natDegree ≤ h+i

theorem pack_weight {f : ℕ → R[X]} (hf : weighted d h 1 f) : cost h (pack d f) := by
  intro i
  have hc : (pack d f).coeff i = if i ∈ range (d+1) then f i else 0 := by
    simp [pack,finset_sum_coeff,coeff_C_mul_X_pow]
  rw [hc]
  split
  next hi => simpa using hf i (Nat.le_of_lt_succ (mem_range.mp hi))
  next => simp

theorem product_weight {p q : (R[X])[X]} (hp : cost h p) (hq : cost k q) :
    cost (h+k) (p*q) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨j,l⟩ hj
  have e : j+l=i := mem_antidiagonal.mp hj
  apply natDegree_mul_le.trans
  exact (Nat.add_le_add (hp j) (hq l)).trans (by omega)

theorem squared_weight {r : IntegralResidual.Data R}
    (a : weighted 36 33 1 r.p₀) (b : weighted 34 31 1 r.p₁)
    (c : weighted 4 4 1 r.q) : weighted 72 66 1 (marker r).coeff := by
  intro i _
  have x := pack_weight a
  have y := pack_weight b
  have z := pack_weight c
  rw [marker,sq,sq,coeff_sub,one_mul]
  exact (natDegree_sub_le _ _).trans (max_le (product_weight x x i)
    (product_weight z (product_weight y y) i))

end SU8.SourceForms
