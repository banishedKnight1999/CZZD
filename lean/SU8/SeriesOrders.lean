import SU8.GramDrop
import Mathlib.RingTheory.PowerSeries.Order

/-! Appendix C.2. Work with the Taylor series of each branch. All
order comparisons are exact, including the change of local coordinate
from z to a square root. No analytic approximation is used. -/
open Matrix PowerSeries SU8.GramDrop
noncomputable section
namespace SU8.BranchSeries
set_option maxHeartbeats 1600000
abbrev S := PowerSeries ℂ
abbrev c := PowerSeries.C ℂ
abbrev at0 := constantCoeff ℂ
abbrev t : S := X
abbrev P := Polynomial ℂ

theorem unit_order {u : S} (h : at0 u ≠ 0) : order u = 0 := by
  by_contra he
  have h₁ : (↑(0:ℕ) : ℕ∞) < order u := by simpa using (pos_iff_ne_zero.mpr he)
  exact h (by simpa only [coeff_zero_eq_constantCoeff] using coeff_of_lt_order _ h₁)

theorem order_dvd {u : S} {n : ℕ} (h : t^n ∣ u) : (n : ℕ∞) ≤ order u := by
  obtain ⟨b,rfl⟩ := h
  rw [order_mul,order_X_pow]
  exact le_self_add

def along (z : ℂ) (w : S) := Polynomial.eval₂RingHom c (c z + w)

theorem along_zero (p : P) (z : ℂ) {w : S} (h : at0 w = 0) :
    at0 (along z w p) = p.eval z := by
  change at0 (Polynomial.eval₂ c (c z+w) p) = _
  rw [Polynomial.hom_eval₂,map_add,h,add_zero,constantCoeff_C,constantCoeff_comp_C]
  rfl

theorem along_order {p : P} (hp : p ≠ 0) (z : ℂ) {w : S} (h : at0 w = 0) :
    order (along z w p) = (↑(p.rootMultiplicity z) : ℕ∞) * order w := by
  obtain ⟨q,hq,hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hu : at0 (along z w q) ≠ 0 := by
    rw [along_zero q z h];exact fun he => hn (Polynomial.dvd_iff_isRoot.mpr he)
  have hx : along z w (Polynomial.X-Polynomial.C z) = w := by
    rw [map_sub]
    change Polynomial.eval₂ c (c z+w) Polynomial.X - Polynomial.eval₂ c (c z+w) (Polynomial.C z) = w
    rw [Polynomial.eval₂_C,Polynomial.eval₂_X,add_sub_cancel_left]
  conv_lhs => rw [hq]
  rw [map_mul,map_pow,hx,order_mul,unit_order hu,add_zero,order_pow,nsmul_eq_mul]

theorem product_order {z : ℂ} {p : P} {u f g w : S} {r j k : ℕ}
    (hp : p ≠ 0) (hu : at0 u ≠ 0) (hw : at0 w = 0) (hr : order w = ↑r)
    (he : f*g ∣ u * along z w p)
    (hf : (↑j : ℕ∞) ≤ order f) (hg : (↑k : ℕ∞) ≤ order g) :
    j+k ≤ p.rootMultiplicity z * r := by
  obtain ⟨a,ha⟩ := he
  have eq := congrArg order ha
  rw [order_mul,unit_order hu,zero_add,along_order hp z hw,hr,order_mul,order_mul] at eq
  apply ENat.coe_le_coe.mp
  rw [Nat.cast_add,Nat.cast_mul,eq]
  exact (add_le_add hf hg).trans le_self_add

def RankOne (N : M S) := ∃ a b : Fin 3 → ℂ, ∀ i j, at0 (N i j) = a i * b j

theorem G_order {N : M S} (h : RankOne N) : (↑(2:ℕ) : ℕ∞) ≤ order (G N) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨B,hu,ha,hb⟩ := constant_kernel (N:=at0.mapMatrix N) (a:=a) (b:=b) h
  have unit : IsUnit (c.mapMatrix B).det := by rw [← RingHom.map_det];exact (isUnit_iff_ne_zero.mpr hu).map c
  apply order_dvd
  apply rank_drop N (c.mapMatrix B) unit
  · intro i
    rw [X_dvd_iff,mul_apply,map_sum]
    simpa only [mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,map_mul,constantCoeff_C] using ha i
  · intro i
    rw [X_dvd_iff,mul_apply,map_sum]
    simpa only [mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,map_mul,constantCoeff_C,transpose_apply] using hb i

theorem marker_order {f a d : S} {N : M S} {k : ℕ} (hd : at0 d ≠ 0)
    (ha : order a = ↑k) (h : RankOne N) (he : d^3*f = a^3*G N) :
    (↑(3*k+2 : ℕ) : ℕ∞) ≤ order f := by
  have eq := congrArg order he
  rw [order_mul,order_mul,order_pow,unit_order hd,smul_zero,zero_add,order_pow,ha,
    nsmul_eq_mul] at eq
  rw [eq,Nat.cast_add,Nat.cast_mul]
  exact add_le_add le_rfl (G_order h)

theorem singular_order {A : M S} (h : ∀ i j, t^2 ∣ A i j) :
    (↑(6:ℕ) : ℕ∞) ≤ order A.det := by
  choose B hB using h
  have ha : A = t^2 • Matrix.of B := by ext i j : 1;exact hB i j
  apply order_dvd
  rw [ha,det_smul,Fintype.card_fin,← pow_mul]
  exact dvd_mul_right _ _

end SU8.BranchSeries
