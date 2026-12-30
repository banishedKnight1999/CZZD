import SU8.Elimination

/-! Appendix C.2. Clear all leading-coefficient denominators at once.
The three entries in Elimination.row j represent c^j reduced by the cubic,
multiplied by the common power lambda^(m+2). -/
open Matrix Finset SU8.Elimination
noncomputable section
namespace SU8.CubicColumns
set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R] {m d : ℕ}
abbrev V (R : Type) := Fin 3 → R

def step (b : ℕ → R) (v : V R) : V R :=
  ![-b 0*v 2,b 3*v 0-b 1*v 2,b 3*v 1-b 2*v 2]
def powers (b : ℕ → R) : ℕ → V R
  | 0 => ![1,0,0]
  | k+1 => step b (powers b k)
def col (m : ℕ) (b : ℕ → R) (j : ℕ) (i : Fin 3) :=
  (b 3)^(m+2-j) * powers b j i

theorem relation (b : ℕ → R) (v : V R) (i : Fin 3) :
    b 0 * b 3^2 * v i + b 1 * b 3 * step b v i + b 2 * step b (step b v) i +
     step b (step b (step b v)) i = 0 := by
  fin_cases i <;> simp [step] <;> ring

theorem vanishes (b : ℕ → R) {s : ℕ} (hs : s < m) (i : Fin 3) :
    ∑ k ∈ range (3+1), b k * col m b (k+s) i = 0 := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,zero_add,Nat.add_comm 1 s,Nat.add_comm 2 s,Nat.add_comm 3 s]
  let r := m+2-(s+3)
  simp only [col,powers,show m+2-s = r+3 by unfold r;omega,
    show m+2-(s+1)=r+2 by unfold r;omega,show m+2-(s+2)=r+1 by unfold r;omega,
    show m+2-(s+3)=r from rfl,pow_add]
  have eq := congrArg (fun z => b 3^r*b 3*z) (relation b (powers b s) i)
  dsimp only at eq
  linear_combination eq

theorem initial (b : ℕ → R) (i j : Fin 3) :
    col m b i.val j = if i = j then b 3^(m+2) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [col,powers,step,pow_add] <;> ring

theorem row_action {s n : ℕ} (hn : s+d < n) (f : ℕ → R) (x : ℕ → R) :
    ∑ j : Fin n, Elimination.row d f s j.val * x j.val = ∑ i ∈ range (d+1), f i * x (i+s) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Elimination.row d f s j * x j)]
  have he : ∑ j ∈ filter (fun j => s ≤ j ∧ j ≤ s+d) (range n), Elimination.row d f s j * x j =
      ∑ j ∈ range n, Elimination.row d f s j * x j := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    simp only [mem_filter,hi,true_and] at h
    simp [Elimination.row,h]
  rw [← he]
  refine sum_bij' (fun j _ => j-s) (fun k _ => k+s) ?_ ?_ ?_ ?_ ?_
  all_goals intro k hk; simp only [mem_filter,mem_range] at hk ⊢
  · omega
  · omega
  · omega
  · omega
  · have h : s ≤ k ∧ k ≤ s+d := hk.2
    rw [Elimination.row,if_pos h,Nat.sub_add_cancel h.1]

def transform (m : ℕ) (b : ℕ → R) : Matrix (Fin (m+3)) (Fin (m+3)) R :=
  Matrix.of fun i j => if h : j.val < m then
    (if i.val = j.val+3 then 1 else 0)
    else col m b i.val ⟨j.val-m,by omega⟩

theorem high (b : ℕ → R) (i : Fin (m+3)) (j : Fin m) :
    transform m b i (Fin.castAdd 3 j) = if i.val = j.val+3 then 1 else 0 := by
  simp [transform,j.isLt]

theorem low (b : ℕ → R) (i : Fin (m+3)) (j : Fin 3) :
    transform m b i (Fin.natAdd m j) = col m b i.val j := by
  simp [transform]

def tailBlock (m : ℕ) (b g : ℕ → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => ∑ k ∈ range (m+1), g k * col m b (k+j.val) i

end SU8.CubicColumns
