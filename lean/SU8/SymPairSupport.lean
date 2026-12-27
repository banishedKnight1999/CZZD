import SU8.SymPairTable

/-! # Exhaustive support choices for Lemma 7.1

Each of the six off-diagonal Bell pairs can be equal or opposite.
A support containing the skew coordinate 2 corresponds to the opposite
case.  In every branch `circle_choice` includes the identically zero row.
-/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

theorem coordinate {r : Rv} (D : Fin 4 → ℂ)
    (hc : r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0 ∨ r 3 = 0) : Prepared r D := by
  rcases hc with h|h|h|h
  · apply prepare 0 0 1 0 0 0 1 0 <;> try simp [h]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [table]
  · apply prepare 0 0 0 1 0 0 0 1 <;> try simp [h]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [table]
  · apply prepare 1 0 0 0 1 0 0 0 <;> try simp [h]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [table]
  · apply prepare 0 1 0 0 0 1 0 0 <;> try simp [h]
    ext i j
    rw [mul_diagonal,diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [table]

theorem bell12 {D : Fin 4 → ℂ} (r : Rv) (h : D 2 = D 1) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (r 1)
  refine prepare u 0 0 v u 0 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell12_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 2 = -D 1) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (-r 3) (r 0)
  refine prepare 0 u v 0 0 u v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell03 {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (r 1)
  refine prepare u 0 0 (-v) u 0 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell03_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = -D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (-r 3) (r 0)
  refine prepare 0 u (-v) 0 0 u v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell13 {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = D 1) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (-r 3) (r 1)
  refine prepare 0 u 0 v 0 u 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell13_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = -D 1) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (r 0)
  refine prepare u 0 v 0 u 0 v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell02 {D : Fin 4 → ℂ} (r : Rv) (h : D 2 = D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (-r 3) (r 1)
  refine prepare 0 u 0 (-v) 0 u 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell02_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 2 = -D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (r 0)
  refine prepare u 0 (-v) 0 u 0 v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell23 {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = D 2) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (-r 3)
  refine prepare u v 0 0 u v 0 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell23_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 3 = -D 2) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 0) (r 1)
  refine prepare 0 0 u v 0 0 u v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell01 {D : Fin 4 → ℂ} (r : Rv) (h : D 1 = D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 2) (-r 3)
  refine prepare u (-v) 0 0 u v 0 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem bell01_neg {D : Fin 4 → ℂ} (r : Rv) (h : D 1 = -D 0) : Prepared r D := by
  obtain ⟨u,v,hn,hy⟩ := Junction.circle_choice (r 0) (r 1)
  refine prepare 0 0 u (-v) 0 0 u v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

end SU8.SymPair
