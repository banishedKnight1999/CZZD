import SU8.CodeCheck

/-! The stereographic decoder uses one common positive integer
for all coordinates of a point, including the equator and poles. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
variable {r : ℕ}

def sumSq (a : Block p r) := ∑ i, (a i).val ^ 2
def factor (a : Block p r) := radius p ^ 2 + sumSq a
def coord (a : Block p r) : Fin (r+1) → ℤ :=
  Fin.cons (radius p ^ 2 - sumSq a) fun i => 2*radius p*(a i).val

theorem radius_real (p : ℕ) : (radius p:ℝ) = Budget.denom p := by
  simp [radius,Budget.denom]

theorem factor_pos (a : Block p r) : 0 < factor a := by
  have h : 0 < radius p := by
    have e : 0 < (radius p:ℝ) := by rw [radius_real];exact Budget.denom_pos p
    exact_mod_cast e
  have g : 0 ≤ sumSq a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold factor
  positivity

theorem factor_bound (a : Block p r) (h : r ≤ 3) : factor a ≤ 4 * radius p ^ 2 := by
  have e : sumSq a ≤ ∑ _i : Fin r, radius p ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_sq' (a i).property.1 (a i).property.2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have f := e.trans (mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ 3 by exact_mod_cast h) (sq_nonneg _))
  unfold factor
  linarith

theorem norm2_scaled (a : Block p r) :
    norm2 (scaled a) = (sumSq a:ℝ) / Budget.denom p ^ 2 := by
  simp only [sumSq,norm2,scaled,div_pow,← Finset.sum_div,Int.cast_sum,Int.cast_pow]

theorem coord_real (a : Block p r) (i : Fin (r+1)) :
    (coord a i:ℝ) = (factor a:ℝ) * (decodePoint a).val i := by
  have t := Budget.denom_pos p
  have u : 0 < (sumSq a:ℝ) + Budget.denom p ^ 2 := by
    have f : 0 < (factor a:ℝ) := by exact_mod_cast factor_pos a
    rw [add_comm,← radius_real]
    simpa [factor] using f
  have u' : 0 < Budget.denom p ^ 2 + (sumSq a:ℝ) := by rw [add_comm];exact u
  cases i using Fin.cases with
  | zero =>
    simp only [coord,Fin.cons_zero,decodePoint,point,Int.cast_sub,Int.cast_pow,
      norm2_scaled,factor,Int.cast_add,radius_real]
    field_simp
  | succ i =>
    simp only [coord,Fin.cons_succ,decodePoint,point,Int.cast_mul,Int.cast_ofNat,
      norm2_scaled,scaled,factor,Int.cast_add,Int.cast_pow,radius_real]
    field_simp
    ring

end SU8.IntegerVerifier
