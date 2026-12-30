import SU8.PaperCertificate

/-! Clearing the quotient denominator without losing its reduction.
A primitive integral divisor divides the integer numerator. Its content
is a unit modulo the chosen prime since the leading coefficient survives. -/
open Polynomial
noncomputable section
namespace SU8.IntegralTransfer

abbrev rat := algebraMap ℤ ℚ
variable {k : Type} [Field k]

theorem rat_ne {a : ℤ} (h : a ≠ 0) : rat a ≠ 0 :=
  fun e => h (IsFractionRing.injective ℤ ℚ (e.trans (map_zero rat).symm))

theorem scalar_unit {a : ℤ} (h : a ≠ 0) : IsUnit (C (rat a)) :=
  isUnit_C.mpr (isUnit_iff_ne_zero.mpr (rat_ne h))

theorem primitive {N D : ℤ[X]} (hn : N ≠ 0) (div : D.map rat ∣ N.map rat) :
    D.primPart ∣ N := by
  have h := (Polynomial.map_dvd rat (primPart_dvd D)).trans div
  rw [N.eq_C_content_mul_primPart,Polynomial.map_mul,Polynomial.map_C] at h
  have hu := scalar_unit (mt content_eq_zero_iff.mp hn)
  apply ((isPrimitive_primPart D).dvd_primPart_iff_dvd hn).mp
  exact (isPrimitive_primPart D).dvd_of_fraction_map_dvd_fraction_map
    (isPrimitive_primPart N) (hu.dvd_mul_left.mp h)

theorem lead (f : ℤ →+* k) (D : ℤ[X]) (hn : D.map f ≠ 0)
    (hb : D.natDegree ≤ (D.map f).natDegree) : f D.leadingCoeff ≠ 0 :=
  fun h => (not_lt_of_ge hb) (natDegree_map_lt h hn)

theorem quotient (f : ℤ →+* k) {N D : ℤ[X]} {s : ℚ[X]} {t : k[X]}
    (hn : f N.leadingCoeff ≠ 0) (hd : f D.leadingCoeff ≠ 0)
    (e : s * D.map rat = N.map rat) (et : t * D.map f = N.map f) :
    ∃ T : ℤ[X], f D.content ≠ 0 ∧ f T.leadingCoeff ≠ 0 ∧
      T.map rat = C (rat D.content) * s ∧ T.map f = C (f D.content) * t := by
  have nz : N ≠ 0 := by intro h; rw [h,leadingCoeff_zero,map_zero] at hn;exact hn rfl
  have dz : D ≠ 0 := by intro h; rw [h,leadingCoeff_zero,map_zero] at hd;exact hd rfl
  have fc : f D.content ≠ 0 := by
    have b := congrArg (fun p : ℤ[X] => f p.leadingCoeff) D.eq_C_content_mul_primPart
    simp only [leadingCoeff_mul,leadingCoeff_C,map_mul] at b
    exact left_ne_zero_of_mul (b ▸ hd : f D.content * f D.primPart.leadingCoeff ≠ 0)
  obtain ⟨T,hT⟩ := primitive nz (show D.map rat ∣ N.map rat from ⟨s,by rw [mul_comm,e]⟩)
  have hl : f T.leadingCoeff ≠ 0 := by
    rw [hT,leadingCoeff_mul,map_mul] at hn;exact right_ne_zero_of_mul hn
  have mul : T * D = C D.content * N := by
    calc
      _ = T*(C D.content * D.primPart) := congrArg (T * ·) D.eq_C_content_mul_primPart
      _ = _ := by rw [hT];ring
  have hD : D.map rat ≠ 0 := fun h => dz (Polynomial.map_injective rat
    (IsFractionRing.injective ℤ ℚ) (h.trans (Polynomial.map_zero _).symm))
  have hD' : D.map f ≠ 0 := by
    rw [← leadingCoeff_ne_zero,leadingCoeff_map_of_leadingCoeff_ne_zero f hd]; exact hd
  refine ⟨T,fc,hl,mul_right_cancel₀ hD ?_,mul_right_cancel₀ hD' ?_⟩
  · rw [mul_assoc,e,← Polynomial.map_mul,mul,Polynomial.map_mul,Polynomial.map_C]
  · rw [mul_assoc,et,← Polynomial.map_mul,mul,Polynomial.map_mul,Polynomial.map_C]

local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩

theorem scaled_coprime (f : ℤ →+* SU8.Residue.K) {N D A : ℤ[X]} {s : ℚ[X]} {t : SU8.Residue.K[X]}
    (hn : f N.leadingCoeff ≠ 0) (hd : f D.leadingCoeff ≠ 0)
    (e : s * D.map rat = N.map rat) (et : t * D.map f = N.map f)
    (ht : IsCoprime t (derivative t * A.map f)) :
    IsCoprime s (derivative s * A.map rat) := by
  obtain ⟨T,hc,hT,q,u⟩ := quotient f hn hd e et
  have a := SU8.Residue.lift_bad_locus T A f hT t (A.map f) _ 1 hc one_ne_zero u
    (by rw [map_one,one_mul]) ht
  rw [q,derivative_mul,derivative_C,zero_mul,zero_add,mul_assoc] at a
  exact a.of_mul_left_right.of_mul_right_right

end SU8.IntegralTransfer
