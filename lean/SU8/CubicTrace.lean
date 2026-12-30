import SU8.ScaledGram
import SU8.SignalBlocks

/-! The scalar cubic is the difference of the two diagonal cubic
traces, up to the common scale. Their sum vanishes by the off-diagonal
block equation, including at singular blocks. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ScaledGram
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R] {W ω m : R} {H G K J : M 4 R}

theorem cubic_diff (h : ω^2 = W) (A B : M 4 R) :
    let X := component ω A B
    let Y := component ω (-A) B
    (X*(X*X)).trace - (Y*(Y*Y)).trace = 2*scale R^3*cubic W A B := by
  have t₁ : (B*(A*B)).trace = (A*(B*B)).trace := by
    rw [trace_mul_comm,Matrix.mul_assoc]
  have t₂ : (B*(B*A)).trace = (A*(B*B)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [component,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg,trace_add,trace_smul,smul_eq_mul,trace_neg,t₁,t₂,
    cubic,← h]
  ring

structure SquareLaw (H J K G : M 4 R) (m : R) : Prop where
  left : J*K = m • (1:M 4 R) - H^2
  right : K*J = m • (1:M 4 R) - G^2
  lower : K*H = -(G*K)

theorem square_law
    (h : fromBlocks H J K G * fromBlocks H J K G = m • (1:Full R)) :
    SquareLaw H J K G m := by
  rw [fromBlocks_multiply,← fromBlocks_one,fromBlocks_smul,smul_zero,fromBlocks_inj] at h
  refine ⟨?_,?_,eq_neg_of_add_eq_zero_left h.2.2.1⟩
  · rw [sq,← h.1];abel
  · rw [sq,← h.2.2.2];abel

theorem SquareLaw.cubic_sum (h : SquareLaw H J K G m)
    (h₁ : H.trace = 0) (h₂ : G.trace = 0) :
    (H*(H*H)).trace + (G*(G*G)).trace = 0 := by
  have e : (H*(J*K)).trace = -(G*(K*J)).trace := by
    rw [trace_mul_comm,Matrix.mul_assoc,h.lower,Matrix.mul_neg,trace_neg,
      trace_mul_comm J _,Matrix.mul_assoc]
  rw [h.left,h.right,sq,sq,Matrix.mul_sub,Matrix.mul_sub,mul_smul_comm,mul_smul_comm,
    mul_one,mul_one,trace_sub,trace_sub,trace_smul,trace_smul,h₁,h₂,smul_zero] at e
  linear_combination -e

theorem SquareLaw.vanish [IsDomain R] [CharZero R] (h : SquareLaw H J K G m)
    (h₁ : H.trace = 0) (h₂ : G.trace = 0)
    (hd : (H*(H*H)).trace - (G*(G*G)).trace = 0) :
    (H*(H*H)).trace = 0 ∧ (G*(G*G)).trace = 0 := by
  have e := h.cubic_sum h₁ h₂
  constructor <;> apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  · linear_combination e+hd
  · linear_combination e-hd

end SU8.RotatedBlocks
