import SU8.SeriesMarker

/-! A real Gram pair cannot give a simple zero of either projection.
For the product we square the unnormalised polar factor at ρ = 0.
For the difference we square the centred Gram matrix. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour SU8.BranchSeries SU8.BranchFiber
noncomputable section
namespace SU8.GramContact
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

variable {R : Type} [CommRing R] {D : M 4 R} {u v : R}

def gap (D : M 4 R) (s : R) := (2:R) • D-s • (1 : M 4 R)
def rest (D : M 4 R) (s : R) := s • (1 : M 4 R) - D

theorem square_gap (h : Law D u v) :
    gap D u * gap D u = (u^2-4*v) • (1:M 4 R) := by
  simp only [gap,Matrix.mul_sub,Matrix.sub_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,h.sq]
  module

theorem square_rest {K J : M 4 R} (h : Law (J*K) u v) :
    (rest (J*K) u * J)*(K*rest (J*K) u) = v • rest (J*K) u := by
  have e : rest (J*K) u * (J*K) = v • (1:M 4 R) := by
    rw [rest,Matrix.sub_mul,smul_mul_assoc,one_mul,h.sq]
    module
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ J K,e,smul_mul_assoc,one_mul]

variable {A B K J : M 4 S} {s q : S}

theorem real_trace (h : Law (J*K) s q) (ha : at0.mapMatrix J = (at0.mapMatrix K)ᴴ) :
    star (at0 s) = at0 s := by
  have e := congrArg at0 h.tr
  rw [trace_map,map_mul,ha,map_mul,map_ofNat] at e
  have l := congrArg star e
  rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,StarMul.star_mul,star_ofNat,
    e,mul_comm (star (at0 s))] at l
  exact (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) l).symm

theorem double (ha : at0.mapMatrix A = 0) (hb : at0.mapMatrix B = 0) :
    t^2 ∣ (A*B).trace := by
  rw [trace]
  apply Finset.dvd_sum
  intro i _
  rw [diag_apply,mul_apply]
  apply Finset.dvd_sum
  intro j _
  rw [sq]
  exact mul_dvd_mul (PowerSeries.X_dvd_iff.mpr (congrFun (congrFun ha i) j))
    (PowerSeries.X_dvd_iff.mpr (congrFun (congrFun hb j) i))

open scoped ComplexOrder in
theorem contact {r : S} {E : M 4 S}
    (he : A*B = r • E) (ha : at0.mapMatrix A = (at0.mapMatrix B)ᴴ)
    (ht : at0 E.trace ≠ 0) (hz : at0 r = 0) : t^2 ∣ r := by
  have v := congrArg at0.mapMatrix he
  rw [map_mul,ha,smul_map,hz,zero_smul] at v
  have b := Matrix.conjTranspose_mul_self_eq_zero.mp v
  have z := double (ha.trans (by rw [b,conjTranspose_zero])) b
  have h : IsUnit E.trace := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ht)
  rwa [he,trace_smul,smul_eq_mul,h.dvd_mul_right] at z

theorem at_discriminant (h : Law (J*K) s q) (ha : at0.mapMatrix J = (at0.mapMatrix K)ᴴ)
    (hz : at0 (s^2-4*q) = 0) : t^2 ∣ s^2-4*q := by
  apply contact (square_gap h) _ _ hz
  · simp only [gap,map_sub,smul_map,map_ofNat,map_one,map_mul,ha,conjTranspose_sub,
      conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one,
      star_ofNat,real_trace h ha]
  · rw [trace_one,Fintype.card_fin,map_natCast]
    norm_num

theorem at_product (h : Law (J*K) s q) (ha : at0.mapMatrix J = (at0.mapMatrix K)ᴴ)
    (hz : at0 q = 0) (hn : at0 s ≠ 0) : t^2 ∣ q := by
  apply contact (square_rest h) _ _ hz
  · simp only [rest,map_sub,smul_map,map_one,map_mul,ha,conjTranspose_sub,
      conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one,
      real_trace h ha]
  · have e : (rest (J*K) s).trace = 2*s := by
      rw [rest,trace_sub,trace_smul,trace_one,Fintype.card_fin,h.tr,smul_eq_mul]
      norm_num
      ring
    rw [e,map_mul,map_ofNat]
    exact mul_ne_zero (by norm_num) hn

end SU8.GramContact
