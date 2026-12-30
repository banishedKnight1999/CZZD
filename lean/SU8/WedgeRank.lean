import SU8.RankFactor
import SU8.SeriesBranches

/-! The exterior matrix at a rank drop. Factoring through a
two-dimensional space leaves one alternating coefficient. Factoring
through a line annihilates every alternating form. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour SU8.BranchSeries
noncomputable section
namespace SU8.WedgeRank
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

variable {n : ℕ} {A : M 4 ℂ}

theorem alternating (B : Rect 4 n) (h : Aᵀ = -A) :
    (Bᵀ*A*B)ᵀ = -(Bᵀ*A*B) := by
  rw [transpose_mul,transpose_mul,transpose_transpose,h,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

theorem diag {D : M n ℂ} (h : Dᵀ = -D) (i : Fin n) : D i i = 0 := by
  have e : D i i = -(D i i) := congrArg (fun X : M n ℂ => X i i) h
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul,mul_zero]
  exact add_eq_zero_iff_eq_neg.mpr e

def J : M 2 ℂ := !![0,1;-1,0]

theorem single {D : M 2 ℂ} (h : Dᵀ = -D) : D = D 0 1 • J := by
  have e : D 1 0 = -(D 0 1) := congrArg (fun X : M 2 ℂ => X 0 1) h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,diag h,e]

theorem through_one (B : Rect 4 1) (C : Rect 1 4) (h : Aᵀ = -A) :
    (B*C)ᵀ * A * (B*C) = 0 := by
  have e : Bᵀ*A*B = 0 := by
    ext i j
    rw [Subsingleton.elim j i,diag (alternating B h),zero_apply]
  have q : (B*C)ᵀ * A * (B*C) = Cᵀ*(Bᵀ*A*B)*C := by simp only [transpose_mul,Matrix.mul_assoc]
  rw [q,e,Matrix.mul_zero,Matrix.zero_mul]

theorem through_two (B : Rect 4 2) (C : Rect 2 4) (h : Aᵀ = -A) :
    (B*C)ᵀ * A * (B*C) = (Bᵀ*A*B) 0 1 • (Cᵀ*J*C) := by
  calc
    _ = Cᵀ*(Bᵀ*A*B)*C := by simp only [transpose_mul,Matrix.mul_assoc]
    _ = _ := by
      conv_lhs => rw [single (alternating B h)]
      rw [Matrix.mul_smul,Matrix.smul_mul]

variable {U V : Family ℂ}

theorem zero (h : ∀ i, (U i)ᵀ = -U i) (ha : A.rank ≤ 1) : wedge U V A A = 0 := by
  have q (i : Fin 3) : Aᵀ*U i*A = 0 := by
    rcases Nat.eq_zero_or_pos A.rank with e|e
    · simp [zero_rank A e]
    obtain ⟨B,C,rfl⟩ := factor A (show A.rank = 1 by omega)
    exact through_one B C (h i)
  ext i j
  rw [wedge,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,q,Matrix.mul_zero,trace_zero,mul_zero,zero_apply]

theorem one (h : ∀ i, (U i)ᵀ = -U i) (ha : A.rank ≤ 2) :
    ∃ a b : Fin 3 → ℂ, ∀ i j, wedge U V A A i j = a i*b j := by
  by_cases l : A.rank ≤ 1
  · rw [zero h l]
    exact ⟨0,0,fun _ _ => by simp⟩
  obtain ⟨B,C,rfl⟩ := factor A (show A.rank = 2 by omega)
  refine ⟨fun i => (Bᵀ*U i*B) 0 1, fun j => half ℂ ^ 2 * ((V j)ᵀ * (Cᵀ*J*C)).trace, ?_⟩
  intro i j
  rw [wedge,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (B*C)ᵀ,
    through_two B C (h i),mul_smul_comm,trace_smul,smul_eq_mul]
  ring

theorem rank_one {P Q : Family S} {L : M 4 S} (h : ∀ i, (P i)ᵀ = -P i)
    (hl : (at0.mapMatrix L).rank ≤ 2) : RankOne (wedge P Q L L) := by
  change ∃ a b : Fin 3 → ℂ, ∀ i j, at0.mapMatrix (wedge P Q L L) i j = _
  rw [wedge_map]
  exact one (fun i => by rw [family,← PolarPolynomial.transpose_map,h,map_neg]) hl

theorem rank_zero {P Q : Family S} {L : M 4 S} (h : ∀ i, (P i)ᵀ = -P i)
    (hl : (at0.mapMatrix L).rank ≤ 1) : ZeroAt (wedge P Q L L) := by
  have e : at0.mapMatrix (wedge P Q L L) = 0 := by
    rw [wedge_map]
    exact zero (fun i => by rw [family,← PolarPolynomial.transpose_map,h,map_neg]) hl
  exact fun i j => congrArg (fun X : M 3 ℂ => X i j) e

end SU8.WedgeRank
