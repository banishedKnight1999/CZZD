import SU8.QuadraticFour

/-! The two traces defining the scaled sum and product of the
eigenvalue pair follow from cyclicity. These identities also apply
when the two eigenvalues coincide. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour
noncomputable section
namespace SU8.ScaledGram
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {R : Type} [CommRing R] (A B : M 4 R) {W ω : R}

def component (ω : R) (A B : M 4 R) := scale R • (A+ω • B)

theorem product (h : ω^2 = W) :
    component (-ω) A B * component ω A B =
      scale R ^ 2 • (gram₀ W A B + ω • gram₁ A B) := by
  rw [← h]
  simp only [component,gram₀,gram₁,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem comm_tr : (gram₁ A B).trace = 0 := by
  rw [gram₁,trace_sub,trace_mul_comm,sub_self]

theorem comm_cross (W : R) : (gram₀ W A B * gram₁ A B).trace = 0 := by
  have e (X Y : M 4 R) : (X*X * (X*Y)).trace = (X*X * (Y*X)).trace := by
    rw [← Matrix.mul_assoc (X*X) Y X,trace_mul_comm _ X]
    simp only [Matrix.mul_assoc]
  rw [gram₀,gram₁,Matrix.sub_mul,smul_mul_assoc,trace_sub,trace_smul,
    Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,e A B,e B A]
  simp only [sub_self,smul_zero]

theorem gram_traces (h : ω^2 = W) :
    let D := gram₀ W A B
    let E := gram₁ A B
    let F := component (-ω) A B * component ω A B
    F.trace = 2*sumPair D ∧ (F*F).trace = 2*(sumPair D)^2 - 4*productPair W D E := by
  dsimp only
  rw [product A B h]
  have e : (gram₁ A B * gram₀ W A B).trace = 0 := by
    rw [trace_mul_comm,comm_cross]
  constructor
  · rw [trace_smul,trace_add,trace_smul,comm_tr,smul_zero,add_zero,smul_eq_mul,sumPair,scale_eq]
    ring
  · simp only [smul_mul_assoc,mul_smul_comm,Matrix.add_mul,Matrix.mul_add,trace_smul,
      trace_add,comm_cross,e,smul_eq_mul,sumPair,productPair,scale_eq]
    ring_nf
    rw [h]
    ring

theorem reverse_traces (h : ω^2 = W) :
    let D := gram₀ W A B
    let E := gram₁ A B
    let F := component ω A B * component (-ω) A B
    F.trace = 2*sumPair D ∧ (F*F).trace = 2*(sumPair D)^2 - 4*productPair W D E := by
  simpa only [neg_neg] using gram_traces A B (show (-ω)^2 = W by rw [neg_sq,h])

end SU8.ScaledGram
