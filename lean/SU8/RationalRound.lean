import SU8.RealStage

/-! A rounded ratio with a positive denominator. The numerator
can have either sign. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

def nearestQ (a b : ℤ) := (2*a+b)/(2*b)

theorem round_ratio (a : ℤ) {b : ℤ} (h : 0 < b) :
    |(nearestQ a b:ℝ) - (a:ℝ)/b| ≤ 1/2 := by
  have e := Newton.quotient (2*a+b) (show 0 < 2*b by omega)
  change (nearestQ a b:ℝ) ≤ ((2*a+b:ℤ):ℝ)/((2*b:ℤ):ℝ) ∧
    ((2*a+b:ℤ):ℝ)/((2*b:ℤ):ℝ) < (nearestQ a b:ℝ)+1 at e
  push_cast at e
  have p : 0 < (b:ℝ) := by exact_mod_cast h
  have k : ((2:ℝ)*a+b)/(2*b) = (a:ℝ)/b+1/2 := by field_simp;ring
  rw [k] at e
  rw [abs_le]
  constructor <;> linarith

theorem Z.nearest (h : Z S z) (g : Z S w) : Z S (fun i x => nearestQ (z i x) (w i x)) :=
  (((Z.const S 2).mul h).add g).div ((Z.const S 2).mul g)

theorem one_presents (h : ℕ) : presents h [-1,1] 1 := by
  have u : 1 ≤ (2:ℤ)^h := one_le_pow₀ (by norm_num)
  refine ⟨?_,⟨1,by simp,by norm_num⟩,?_⟩
  · intro a b
    simp at b
    rcases b with rfl|rfl <;> simpa
  · norm_num [horner]

def invDigit (u : ℤ) (j k : ℕ) := nearestQ (2^(j+k)*u) (u*u)

theorem inv_round (u : ℤ) (j k : ℕ) (e : (u:ℝ)/2^j ≠ 0) :
    |(invDigit u j k:ℝ)/2^k-1/((u:ℝ)/2^j)| ≤ tick (k+1) := by
  have a : (u:ℝ) ≠ 0 := fun w => e (by rw [w,zero_div])
  have b : u ≠ 0 := by exact_mod_cast a
  have q := round_ratio (2^(j+k)*u) (mul_self_pos.mpr b)
  unfold invDigit tick
  rw [pow_succ,show (1:ℝ)/(2^k*2)=1/2/2^k by field_simp;ring]
  have t : ((2^(j+k)*u:ℤ):ℝ)/((u*u:ℤ):ℝ) = (1/((u:ℝ)/2^j))*2^k := by
    push_cast;rw [pow_add];field_simp;ring
  rw [t] at q
  have sub (y z : ℝ) : y/2^k-z=(y-z*2^k)/2^k := by
    rw [sub_div,mul_div_cancel_right₀ _ (by positivity)]
  rw [sub,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^k)]
  exact div_le_div_of_nonneg_right q (by positivity)

end SU8.Circuit
