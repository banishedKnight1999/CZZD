import SU8.BalancedBlocks
import SU8.SeriesBranches

/-! Four complementary singularity tests for the two block columns.
We eliminate one invertible block at a time, so the argument never
requires an inverse of a singular matrix. -/
open Matrix SU8.PolarPolynomial SU8.NewtonFour
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {H J A B C D : M 4 ℂ} {μ : ℂ}

theorem singular_top (hz : H.trace = 0) (hc : (H*(H*H)).trace = 0)
    (hs : (μ^2 • (1:M 4 ℂ)-H^2).det = 0) :
    (H+μ • (1:M 4 ℂ)).det = 0 := by
  have h : Traces H ((H*H).trace/2) := ⟨hz,hc,by ring⟩
  rw [h.squared_det] at hs
  have e := sq_eq_zero_iff.mp hs
  have r : H+μ • (1:M 4 ℂ) = -((-μ) • (1:M 4 ℂ)-H) := by module
  rw [r,det_neg,h.det]
  rw [show (-μ)^4 - (H*H).trace/2*(-μ)^2 + H.det = 0 by
    convert e using 1;ring,mul_zero]

private theorem det_scaled (h : μ ≠ 0) {A : M 4 ℂ}
    (hd : ((2*μ) • A).det = 0) : A.det = 0 := by
  rw [det_smul] at hd
  exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ (mul_ne_zero (by norm_num) h))

theorem column_pair (h : μ ≠ 0) (ht : (H+μ • (1:M 4 ℂ)).det = 0)
    (hj : J.det = 0) (ha : H*A+J*C = μ • A) (hb : H*B+J*D = (-μ) • B) :
    A.det*D.det = 0 ∧ A.det*B.det = 0 := by
  have e : (μ • (1:M 4 ℂ)-H)*A = J*C := by
    rw [Matrix.sub_mul,smul_mul_assoc,one_mul,← ha];abel
  have f : (μ • (1:M 4 ℂ)-H)*B = (2*μ) • B+J*D := by
    rw [Matrix.sub_mul,smul_mul_assoc,one_mul,show H*B = (-μ) • B - J*D from
      eq_sub_of_add_eq hb]
    module
  have g : (H+μ • (1:M 4 ℂ))*A = (2*μ) • A-J*C := by
    rw [Matrix.add_mul,smul_mul_assoc,one_mul,show H*A = μ • A-J*C from eq_sub_of_add_eq ha]
    module
  have k : (H+μ • (1:M 4 ℂ))*B = -(J*D) := by
    rw [Matrix.add_mul,smul_mul_assoc,one_mul,show H*B = (-μ) • B-J*D from
      eq_sub_of_add_eq hb]
    module
  constructor
  · by_cases hd : D.det = 0
    · rw [hd,mul_zero]
    have r : (H+μ • (1:M 4 ℂ))*(A - B*(D⁻¹*C)) = (2*μ) • A := by
      rw [Matrix.mul_sub,g,← Matrix.mul_assoc _ B _,k,Matrix.neg_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc D,Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hd),one_mul]
      abel
    apply mul_eq_zero_of_left
    apply det_scaled h
    rw [← r,det_mul,ht,zero_mul]
  · by_cases hd : A.det = 0
    · rw [hd,zero_mul]
    have r : J * (C*(A⁻¹*B)-D) = (2*μ) • B := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc J,← e,Matrix.mul_assoc,← Matrix.mul_assoc A,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),one_mul,f,add_sub_cancel_right]
    apply mul_eq_zero_of_right
    apply det_scaled h
    rw [← r,det_mul,hj,zero_mul]

end SU8.RotatedBlocks
