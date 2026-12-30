import SU8.QuadraticFour
import Mathlib.Data.Matrix.Rank
import SU8.BranchFiber

/-! A rank factorization over the residue field of a local branch.
In dimensions zero and one the second trace equals the square
of the first trace. -/
open Matrix Module SU8.PolarPolynomial
noncomputable section
namespace SU8.QuadraticFour
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

theorem factor {m n k : ℕ} (A : Rect m n) (h : A.rank = k) :
    ∃ (B : Rect m k) (C : Rect k n), A = B*C := by
  let V := Submodule.span ℂ (Set.range A.col)
  have hr : finrank ℂ V = k := (rank_eq_finrank_span_cols A).symm.trans h
  let b := finBasisOfFinrankEq ℂ V hr
  let v (j : Fin n) : V := ⟨A.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨Matrix.of fun i t => (b t).val i,Matrix.of fun t j => b.repr (v j) t,?_⟩
  ext i j
  have e := congrArg (fun y : V => y.val i) (b.sum_repr (v j))
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at e
  rw [mul_apply]
  simp only [of_apply,mul_comm]
  simpa only [mul_comm] using e.symm

theorem zero_rank {m n : ℕ} (A : Rect m n) (h : A.rank = 0) : A = 0 := by
  obtain ⟨B,C,rfl⟩ := factor A h
  ext i j
  simp only [mul_apply,Finset.univ_eq_empty,Finset.sum_empty,zero_apply]

theorem rank_one {n : ℕ} (A : M n ℂ) (h : A.rank ≤ 1) :
    ∃ a b : Fin n → ℂ, ∀ i j, A i j = a i*b j := by
  rcases Nat.eq_zero_or_pos A.rank with e|e
  · exact ⟨0,0,fun i j => by simp [zero_rank A e]⟩
  obtain ⟨B,C,h₁⟩ := factor A (show A.rank = 1 by omega)
  refine ⟨fun i => B i 0,C 0,fun i j => ?_⟩
  rw [h₁,mul_apply,Fin.sum_univ_one]

theorem trace_rank_one {n : ℕ} (A : M n ℂ) (h : A.rank ≤ 1) :
    (A*A).trace = A.trace^2 := by
  obtain ⟨a,b,ha⟩ := rank_one A h
  simp only [trace,diag_apply,mul_apply,ha,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end SU8.QuadraticFour
