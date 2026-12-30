import SU8.EvenFour
import Mathlib.Tactic.Module

/-! The quadratic identity for D, including the repeated-root
case. No diagonalizability hypothesis is required. -/
open Matrix SU8.PolarPolynomial SU8.NewtonFour
noncomputable section
namespace SU8.QuadraticFour
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

variable {R T : Type} [CommRing R] [CommRing T] {D A : M 4 R} {m s q : R}

structure Law (D : M 4 R) (s q : R) : Prop where
  tr : D.trace = 2*s
  sq : D*D = s • D - q • (1 : M 4 R)
  det : ∀ z : R, (z • (1 : M 4 R)-D).det = (z^2-s*z+q)^2

theorem Law.constant (h : Law D s q) : D.det = q^2 := by
  have hd := h.det 0
  rw [zero_smul,zero_sub,det_neg,Fintype.card_fin] at hd
  simpa [show (-1:R)^4=1 by ring] using hd

theorem Law.second (h : Law D s q) :
    (D*D).trace = 2*s^2-4*q := by
  rw [h.sq,trace_sub,trace_smul,trace_smul,h.tr,trace_one,Fintype.card_fin]
  norm_num
  ring

variable [IsDomain R] [CharZero R]

theorem derive (h : D = m • (1 : M 4 R)-A^2) (h₁ : A.trace = 0)
    (h₃ : (A*(A*A)).trace = 0) (hs : D.trace = 2*s)
    (hq : (D*D).trace = 2*s^2-4*q) : Law D s q := by
  have ht : Traces A (2*m-s) := by
    refine ⟨h₁,h₃,?_⟩
    have e := hs
    rw [h,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,sq] at e
    norm_num at e
    linear_combination -e
  let r := m^2-(2*m-s)*m+A.det
  have hc : D*D = s • D - r • (1:M 4 R) := by
    have e : (A^2)*(A^2) = (2*m-s) • A^2 - A.det • (1 : M 4 R) := by
      rw [← pow_add]
      exact sub_eq_iff_eq_add.mp ((eq_neg_of_add_eq_zero_left ht.cayley).trans rfl) |>.trans
        (by abel)
    rw [h,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,smul_mul_assoc,
      smul_mul_assoc,mul_smul_comm,mul_smul_comm,one_mul,one_mul,mul_one,e]
    unfold r
    module
  have hr : r = q := by
    rw [hc,trace_sub,trace_smul,trace_smul,hs,trace_one,Fintype.card_fin,smul_eq_mul,
      smul_eq_mul] at hq
    norm_num at hq
    apply mul_left_cancel₀ (by norm_num : (4:R) ≠ 0)
    linear_combination -hq
  refine ⟨hs,hr ▸ hc,fun z => ?_⟩
  have hm : z • (1:M 4 R)-D = -((m-z) • (1:M 4 R)-A^2) := by rw [h];module
  rw [hm,det_neg,Fintype.card_fin,ht.squared_det,← hr]
  unfold r
  ring

end SU8.QuadraticFour
