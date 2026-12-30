import SU8.RankFactor

/-! Rank at the two exceptional fibers. If both off-diagonal
blocks are singular, restricting a block to the image of sI-D
strictly lowers the rank. -/
open Matrix Module SU8.PolarPolynomial
noncomputable section
namespace SU8.QuadraticFour
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {D K J : M 4 ℂ} {s q : ℂ}

theorem square_zero_rank {A : M 4 ℂ} (ha : A*A = 0) : A.rank ≤ 2 := by
  have e := rank_add_rank_le_card_of_mul_eq_zero ha
  rw [Fintype.card_fin] at e
  omega

theorem rank_at_e (hd : D*D = s • D - q • (1:M 4 ℂ)) {a : ℂ}
    (hs : s = 2*a) (hq : q = a^2) : (a • (1 : M 4 ℂ)-D).rank ≤ 2 := by
  apply square_zero_rank
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,one_mul,one_mul,mul_one,hd,hs,hq]
  module

theorem rank_at_q (hd : D*D = s • D) (ht : D.trace = 2*s) (hs : s ≠ 0) :
    (s • (1:M 4 ℂ)-D).rank ≤ 2 := by
  have h : D * (s • (1:M 4 ℂ)-D) = 0 := by
    rw [Matrix.mul_sub,mul_smul_comm,mul_one,hd,sub_self]
  have e := rank_add_rank_le_card_of_mul_eq_zero h
  rw [Fintype.card_fin] at e
  by_contra! more
  have a := trace_rank_one D (by omega)
  rw [hd,trace_smul,smul_eq_mul,ht] at a
  apply (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 2 hs))
  linear_combination -a

theorem strict_rank (A B : M 4 ℂ) {v : Fin 4 → ℂ}
    (h : (A*B) *ᵥ v = 0) (g : B *ᵥ v ≠ 0) : (A*B).rank < B.rank := by
  have lt : LinearMap.ker B.mulVecLin < LinearMap.ker (A*B).mulVecLin := by
    refine lt_of_le_of_ne ?_ ?_
    · intro w hw
      change B *ᵥ w = 0 at hw
      change (A*B) *ᵥ w = 0
      rw [← mulVec_mulVec,hw,mulVec_zero]
    · intro e
      exact g (e.ge (show v ∈ LinearMap.ker (A*B).mulVecLin from h))
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have u := B.mulVecLin.finrank_range_add_finrank_ker
  have w := (A*B).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem singular_rank (hD : D = J*K) (hk : K.det = 0)
    (hd : D*D = s • D) (ht : D.trace = 2*s) (hs : s ≠ 0) :
    (K*(s • (1:M 4 ℂ)-D)).rank ≤ 1 := by
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hk
  have e : (s • (1:M 4 ℂ)-D) *ᵥ v = s • v := by
    rw [sub_mulVec,smul_mulVec_assoc,one_mulVec,hD,← mulVec_mulVec,he,mulVec_zero,sub_zero]
  have z : (K*(s • (1:M 4 ℂ)-D)) *ᵥ v = 0 := by
    rw [← mulVec_mulVec,e,mulVec_smul,he,smul_zero]
  have a := strict_rank K _ z (by rw [e];exact smul_ne_zero hs hv)
  have c := rank_at_q hd ht hs
  omega

end SU8.QuadraticFour
