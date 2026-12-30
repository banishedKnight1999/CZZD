import Mathlib.RingTheory.Polynomial.Content
import SU8.ComputedDisks

/-! Normalize the integer interpolant by the gcd of its coefficients. Orient its
leading coefficient positively before isolating roots. -/
open Polynomial
noncomputable section
namespace SU8.Interpolant
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {p : ℤ[X]} {n v : ℕ}
def oriented (p : ℤ[X]) : ℤ[X] :=
  if p.leadingCoeff < 0 then -p.primPart else p.primPart

theorem content_nonnegative (p : ℤ[X]) : 0 ≤ p.content := by
  rw [content_eq_gcd_range_of_lt p (p.natDegree+1) (Nat.lt_succ_self _),
    Finset.range_add_one,Finset.gcd_insert,← Int.coe_gcd]
  omega

theorem coeff_primitive (hp : p ≠ 0) (j : ℕ) :
    p.primPart.coeff j = p.coeff j / p.content := by
  have h : p.content ≠ 0 := mt content_eq_zero_iff.mp hp
  have e := congrArg (fun q : ℤ[X] => q.coeff j) p.eq_C_content_mul_primPart
  change p.coeff j = (C p.content * p.primPart).coeff j at e
  rw [coeff_C_mul] at e
  rw [e,Int.mul_ediv_cancel_left _ h]

theorem leading_sign (hp : p ≠ 0) : p.leadingCoeff < 0 ↔ p.primPart.leadingCoeff < 0 := by
  have h := lt_of_le_of_ne (content_nonnegative p) (Ne.symm (mt content_eq_zero_iff.mp hp))
  have e := congrArg leadingCoeff p.eq_C_content_mul_primPart
  rw [leadingCoeff_mul,leadingCoeff_C] at e
  rw [e]
  exact ⟨fun a => lt_of_not_ge fun b => not_le.mpr a (mul_nonneg h.le b),mul_neg_of_pos_of_neg h⟩

theorem oriented_primitive (p : ℤ[X]) : (oriented p).IsPrimitive := by
  rw [isPrimitive_iff_content_eq_one,oriented]
  split
  · have e : -p.primPart = C (-1:ℤ)*p.primPart := by simp
    rw [e,content_C_mul,content_primPart,mul_one]
    decide
  exact content_primPart _

theorem oriented_degree (p : ℤ[X]) : (oriented p).natDegree = p.natDegree := by
  unfold oriented
  split <;> simp only [natDegree_neg,natDegree_primPart]

theorem oriented_positive (hp : p ≠ 0) : 0 < (oriented p).leadingCoeff := by
  have e := leadingCoeff_ne_zero.mpr p.primPart_ne_zero
  simp only [oriented,leading_sign hp]
  split
  · rw [leadingCoeff_neg];omega
  omega

theorem oriented_coeff (hp : p ≠ 0) (j : ℕ) :
    (oriented p).coeff j = if p.leadingCoeff < 0 then -(p.coeff j / p.content)
      else p.coeff j / p.content := by
  rw [oriented,← coeff_primitive hp]
  split <;> simp

theorem coeff_bound (hp : p ≠ 0) (j : ℕ) :
    |(oriented p).coeff j| ≤ |p.coeff j| := by
  rw [oriented_coeff hp,apply_ite abs,abs_neg,ite_self,Int.abs_eq_natAbs,Int.abs_eq_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs _ _

end SU8.Interpolant
