import SU8.NineRows
import SU8.CodeWord

/-! One sign bit suffices. The unchanged fixed coupling has zero
length and does not contribute a sign. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def parity (x : QIS63) :=
  let f := rowSign x
  (f 8 ^^ f 7 ^^ f 6 ^^ false) ^^ (f 5 ^^ f 4 ^^ f 3 ^^ f 2 ^^ f 1 ^^ f 0)

def encode (p : ℕ) (x : QIS63) : Code p := (parity x,packets p x)

theorem row_formula (x : QIS63) :
    decode x = row x 8 * row x 7 * row x 6 * fixedC *
      (row x 5 * row x 4 * row x 3 * row x 2 * row x 1 * row x 0) := by
  rw [compensated_table]
  simp [prefix5,suffix,row,Matrix.mul_assoc,K]

theorem gather (x y : QIS63) (m : Fin 9 → ℝ)
    (h : ∀ i, Close (m i) (row x i) (row y i) (rowSign x i)) :
    Close (∑ i, m i) (decode x) (decode y) (parity x) := by
  have f := ((((h 8).mul (h 7)).mul (h 6)).mul (Close.constant (unit_of_SU fixedC_su))).mul
    ((((((h 5).mul (h 4)).mul (h 3)).mul (h 2)).mul (h 1)).mul (h 0))
  have eq : ∑ i, m i = m 8 + m 7 + m 6 + 0 + (m 5 + m 4 + m 3 + m 2 + m 1 + m 0) := by
    simp [Fin.sum_univ_succ]
    ring
  rw [row_formula,row_formula,eq]
  exact f

theorem total_distance (p : ℕ) :
    ∑ i, travelLength p (dimRow i) ≤ geometricBound p := by
  apply sum_block_speeds
  intro i
  have g : (dimRow i:ℝ) = blockDimension i := by
    fin_cases i <;> norm_num [dimRow,blockDimension]
  rw [travelLength,Real.sq_sqrt (by positivity),g]

theorem rounded_distance (p : ℕ) (x : QIS63) :
    F (output (encode p x) - (decode x).submatrix index.symm index.symm) ≤ geometricBound p := by
  have h := (gather x _ (fun i => travelLength p (dimRow i)) (rows p x)).err
  rw [output,norm_index]
  apply le_trans _ (total_distance p)
  change F ((if parity x then -decode (table (packets p x)) else decode (table (packets p x))) -
    decode x) ≤ _
  cases e : parity x
  · simpa [e,flag] using h
  simp only [e,flag,↓reduceIte,neg_smul,one_smul,sub_neg_eq_add] at h ⊢
  rw [← F_neg,neg_sub,sub_neg_eq_add,add_comm]
  exact h

end SU8.Rounding
