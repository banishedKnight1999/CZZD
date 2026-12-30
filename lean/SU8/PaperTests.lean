import SU8.PaperMarker
import SU8.MarkerUnits

/-! Construct the adjugate test from b, q and the two unsquared polynomials. -/
open Polynomial SU8.CubicColumns SU8.Elimination SU8.Compiler
open SU8.Residue.Code SU8.ResidueData SU8.ReducedTransfer SU8.Algorithm
noncomputable section
namespace SU8.PaperTests
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩

structure Coherent (a : Equations) (s : Source) (c : ℝ) : Prop where
  scalar : c ≠ 0
  numerator : s.real.P = C c * raw a
  leading : Represents (a.b 3) (L Lam).value
  linear : Represents (tOne a) (L T1).value

def test (a : Equations) (c z : ℝ) : Test :=
  ⟨atRoot 72 a.b (g a) z,monic (specialize a.b z),
    remCol 72 (specialize a.b z) (specialize (g a) z) 0,
    along 36 a.p₀ z,along 34 a.p₁ z,along 4 a.q z,
    multiplier 72 a.b z,C c * a.b 3 ^ 72⟩

variable {a : Equations} {V : SU8.Proxy.M 7} {s : Source} {z c : ℝ}

theorem pair_test (h : eval z (a.b 3) ≠ 0) :
    Pair a z ↔ (test a c z).solution := by
  have eq (x : ℝ) : along 3 a.b z x = 0 ↔
      SU8.Projection.cubic (monic (specialize a.b z)) x = 0 := by
    rw [along,eval_cubic (b:=specialize a.b z) h,mul_eq_zero]
    exact or_iff_right h
  simp only [Pair,eq,test,Test.solution]

theorem det_scaled (m : ℕ) (b w : Coeff) (z c : ℝ) :
    C c * (syl 3 m b w).det * multiplier m b z =
      (atRoot m b w z).det * (C c * b 3 ^ m) := by
  rw [mul_assoc,atRoot_det,mul_left_comm]

theorem divisor_at (m : ℕ) (b w : Coeff) (z : ℝ) (hl : eval z (b 3) ≠ 0)
    (hm : 0 < m) (ht : eval z (syl 3 m b w).det ≠ 0)
    (x : ℝ) (hx : SU8.Projection.cubic (monic (specialize b z)) x = 0) :
    along m w z x ≠ 0 :=
  divisor m b w z hl hm ht x hx

theorem law (h : Agrees s) (m : s.branches) (a₀ : Coherent a s c)
    (hz : eval z (reduced s.real) = 0) (fr : PhysicalRoot V z ↔ Pair a z) :
    TestLaw V s z (test a c z) := by
  have hl := leading_ne h (h.orders m) hz a₀.leading
  have ht := linear_ne h (h.orders m) hz a₀.linear
  unfold tOne at ht
  refine ⟨atRoot_eval 72 a.b (g a) z hl,?_,multiplier_ne 72 a.b z hl,?_,
    reduction (b:=specialize a.b z) hl 72 (specialize (g a) z) _ _ _ (marker_value a z),
    divisor_at 34 a.b a.p₁ z hl (by decide) ht,fr.trans (pair_test (a:=a) (c:=c) hl)⟩
  · exact (congrArg (· * multiplier 72 a.b z) a₀.numerator).trans (det_scaled 72 a.b (g a) z c)
  · change eval z (C c * a.b 3 ^ 72) ≠ 0
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
    exact mul_ne_zero a₀.scalar (pow_ne_zero _ hl)

theorem recovered (h : Agrees s) (m : s.branches) (a₀ : Coherent a s c)
    (hz : z ∈ queue s) (fr : PhysicalRoot V z ↔ Pair a z) :
    PhysicalRoot V z ↔ 0 < (test a c z).value := by
  have e := (in_queue h m z).mp hz
  exact (sign_test h m e (law h m a₀ e fr)).2.2

end SU8.PaperTests
