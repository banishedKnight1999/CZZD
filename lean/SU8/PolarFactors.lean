import SU8.ExteriorReversal
import SU8.RankCut
import SU8.WedgeRank

/-! Reversal on a formal branch. The scalar δ may vanish at its
center. We cancel its square only as a nonzero power series. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour SU8.ExteriorPair
noncomputable section
namespace SU8.PolarFactors
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {R : Type} [CommRing R] {K J : M 4 R} {s q ρ i : R}

def L (K J : M 4 R) (s ρ : R) := K*((s+ρ) • (1:M 4 R)-J*K)
def delta (s ρ : R) := ρ*(s+2*ρ)

theorem factor_left (K J : M 4 R) (s ρ : R) :
    L J K s ρ = ((s+ρ) • (1:M 4 R)-J*K)*J := by
  rw [L,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    Matrix.mul_assoc]

theorem factor_mul (h : Law (J*K) s q) (hr : ρ^2 = q) :
    L J K s ρ * L K J s ρ = (ρ*delta s ρ) • (1:M 4 R) := by
  let D := J*K
  let A := (s+ρ) • (1:M 4 R)-D
  have hd : D*D = s • D - ρ^2 • (1:M 4 R) := by rw [hr];exact h.sq
  have he : A*D = ρ • D + ρ^2 • (1:M 4 R) := by
    unfold A
    rw [Matrix.sub_mul,smul_mul_assoc,
      one_mul,hd]
    module
  rw [factor_left,L,← Matrix.mul_assoc,Matrix.mul_assoc _ J K]
  change A*D*A = _
  rw [he]
  unfold A delta
  simp only [Matrix.mul_sub,Matrix.add_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,hd]
  module

theorem factor_det (h : Law (J*K) s q) (hr : ρ^2 = q) :
    (L K J s ρ).det = K.det * (delta s ρ)^2 := by
  rw [L,det_mul,h.det,← hr,delta];ring

variable [IsDomain R]

theorem delta_ne (hr : ρ^2 = q) (hq : q ≠ 0) (hd : s^2-4*q ≠ 0) :
    delta s ρ ≠ 0 := by
  apply mul_ne_zero
  · exact fun e => hq (by rw [← hr,e];ring)
  · intro e
    apply hd
    rw [eq_neg_of_add_eq_zero_left e,← hr]
    ring

variable [CharZero R]

theorem reversal (h : Law (J*K) s q) (hi : i^2 = -1) (hr : ρ^2 = q)
    (hq : q ≠ 0) (hd : s^2-4*q ≠ 0) :
    K.det • N i (L J K s ρ) = q • (N i (L K J s ρ))ᵀ := by
  have e := ExteriorPair.reverse hi (factor_mul h hr)
  rw [factor_det h hr,mul_pow,hr,mul_comm K.det,mul_comm q,← smul_smul,← smul_smul] at e
  exact smul_right_injective _ (pow_ne_zero 2 (delta_ne hr hq hd)) e

end SU8.PolarFactors
