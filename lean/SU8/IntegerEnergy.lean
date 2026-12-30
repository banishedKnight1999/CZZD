import SU8.IntegerResidual

/-! The two integers of the squared residual ratio are formed
directly from the word, the input and the requested precision. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
open SU8.Reply SU8.Budget
variable (R : Input) (w : Code p)

def squares := ∑ i, ∑ l, (residual R w i l).norm
def top := (unitBound p ^ 2 * squares R w).toNat
def bottom := (denomBoth w ^ 2).toNat

theorem squares_real :
    (squares R w:ℝ) =
      (denomBoth w:ℝ)^2 * F (output w-inputGrid p (asMatrix R))^2 := by
  simp only [squares,Int.cast_sum,square_entry,F_sq,Finset.mul_sum]

theorem squares_pos : 0 ≤ squares R w := by
  have t : 0 ≤ (squares R w:ℝ) := by rw [squares_real];positivity
  exact_mod_cast t

theorem top_value :
    (top R w:ℝ) = (denomBoth w:ℝ)^2 * Encoding.energy p (asMatrix R) w := by
  have u : ((top R w:ℕ):ℤ) = unitBound p ^ 2 * squares R w :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (squares_pos R w))
  rw [← Int.cast_natCast,u,Int.cast_mul,Int.cast_pow,scale_real,squares_real,Encoding.energy]
  ring

theorem bottom_value : (bottom w:ℝ) = (denomBoth w:ℝ)^2 := by
  rw [← Int.cast_natCast,bottom,Int.toNat_of_nonneg (sq_nonneg _),Int.cast_pow]

theorem bottom_pos : 0 < bottom w := by
  have h : 0 < (bottom w:ℝ) := by
    rw [bottom_value]
    have e := both_pos w
    positivity
  exact_mod_cast h

theorem ratio :
    (top R w:ℝ) / bottom w = Encoding.energy p (asMatrix R) w := by
  have b : 0 < (bottom w:ℝ) := by exact_mod_cast bottom_pos w
  rw [top_value,← bottom_value,mul_div_cancel_left₀ _ b.ne']

end SU8.IntegerVerifier
