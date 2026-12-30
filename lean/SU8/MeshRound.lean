import SU8.ComplexGrid

/-! Produce the integer digits used by the sign program. The
refined centre has one spare bit for rounding onto a coarser grid. -/
open SU8.IntegerProbe
namespace SU8.RootIsolation
set_option maxHeartbeats 850000

def digit (x : ℤ) (h κ : ℕ) := (2*x*2^κ + 2^h) / (2*2^h)

theorem rounded (x : ℤ) (h κ : ℕ) :
    |((digit x h κ:ℤ):ℝ)/2^κ - (x:ℝ)/2^h| ≤ 1/2^(κ+1) := by
  have d := Newton.quotient (2*x*2^κ + 2^h) (by positivity : 0 < (2:ℤ)*2^h)
  change ((digit x h κ:ℤ):ℝ) ≤ _ ∧ _ < ((digit x h κ:ℤ):ℝ) + 1 at d
  push_cast at d
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)] at d
  have hp : 0 < (2:ℝ)^κ*2*2^h := by positivity
  rw [← mul_le_mul_iff_of_pos_right hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,pow_succ]
  have l (u z : ℝ) : (u/2^κ - z/2^h)*(2^κ*2*2^h) = u*(2*2^h)-2*z*2^κ := by field_simp;ring
  rw [l,one_div,← mul_assoc ((2^κ*2:ℝ)⁻¹),inv_mul_cancel₀ (by positivity),one_mul,abs_le]
  constructor <;> linarith

theorem digit_correct (x : ℤ) (h κ : ℕ) {r : ℝ}
    (e : |(x:ℝ)/2^h - r| ≤ tick (κ+1)) :
    |((digit x h κ:ℤ):ℝ)/2^κ - r| ≤ 1/2^κ := by
  apply (abs_sub_le _ ((x:ℝ)/2^h) _).trans
  apply (add_le_add (rounded x h κ) e).trans
  rw [tick,pow_succ]
  field_simp
  exact le_of_eq (by ring)

end SU8.RootIsolation
