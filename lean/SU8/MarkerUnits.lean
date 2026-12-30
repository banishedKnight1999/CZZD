import SU8.CubicAt

/-! Transfer the two nonvanishing conditions in the cubic recovery.
An integral representative may differ by a nonzero real scalar. -/
open Polynomial SU8.Residue SU8.Residue.Code SU8.ResidueData SU8.PaperCertificate
open SU8.IntegralTransfer SU8.ReducedTransfer SU8.Algorithm
noncomputable section
namespace SU8.PaperTests
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def Represents (w : ℝ[X]) (r : K[X]) :=
  ∃ (a : ℤ[X]) (c : ℝ), c ≠ 0 ∧ a.map modP = r ∧ w = C c * (a.map rat).map inc

variable {s : Source} {z : ℝ} {w : ℝ[X]}

theorem marker_unit (h : Agrees s) (o : s.orders) (hz : eval z (reduced s.real) = 0)
    {r : K[X]} (c : IsCoprime (L S).value r) (a : Represents w r) : eval z w ≠ 0 := by
  obtain ⟨b,t,ht,hb,rfl⟩ := a
  have e := h.coprime o b (by
    rw [hb,checked_quotient,← SU8.Residue.Code.eval_der]
    exact coprime_S_d_S.mul_right c)
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  exact mul_ne_zero ht (no_common_zero (real_coprime e).of_mul_right_right hz)

theorem leading_ne (h : Agrees s) (o : s.orders) (hz : eval z (reduced s.real) = 0)
    (a : Represents w (L Lam).value) : eval z w ≠ 0 :=
  marker_unit h o hz coprime_S_Lam a

theorem linear_ne (h : Agrees s) (o : s.orders) (hz : eval z (reduced s.real) = 0)
    (a : Represents w (L T1).value) : eval z w ≠ 0 :=
  marker_unit h o hz coprime_S_T1 a

end SU8.PaperTests
