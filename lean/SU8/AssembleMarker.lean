import SU8.MarkerChecks
import SU8.ExteriorX0
import SU8.ExteriorX1
import SU8.ExteriorX2
import SU8.ExteriorY0
import SU8.ExteriorY1
import SU8.ExteriorY2

/-! Reassemble the two conjugate exterior matrices. Their
symmetric commutators give the same marker in both components. -/
open Matrix SU8.MarkerValues SU8.PackedCubic SU8.PolarPolynomial SU8.PackedMarker
open SU8.SparseMarker SU8.Radical SU8.ExteriorData
noncomputable section
namespace SU8.AssembleMarker
set_option maxHeartbeats 24000000
set_option maxRecDepth 68000
set_option exponentiation.threshold 1100

def unpack (q : R) (A : M 3 (R × R)) : M 3 (Pair q) := fun i j => read q (A i j)

def firstTable : M 3 (R × R) :=
  !![X00, X01, X02;
    X10, X11, X12;
    X20, X21, X22]
def secondTable : M 3 (R × R) :=
  !![Y00, Y01, Y02;
    Y10, Y11, Y12;
    Y20, Y21, Y22]
def scoreAt (q : R) :=
  fastScore (unpack q firstTable) (unpack q secondTable)

theorem evaluate : (scoreAt productValue).a = zeroPart ∧ (scoreAt productValue).b = linearPart := by
  suffices same (scoreAt productValue).a zeroPart ∧ same (scoreAt productValue).b linearPart from
    ⟨same_eq this.1,same_eq this.2⟩
  unfold same
  decide +kernel

attribute [local irreducible] plus minus includeK relation z c PackedLane.prodCode PackedLane.sumCode
set_option maxHeartbeats 950000

theorem reversal {T : Type} [CommRing T] (X Y : M 3 T) :
    fastScore Xᵀ (-Yᵀ) = fastScore X Y := by
  have h : -Yᵀ*Xᵀ-Xᵀ*(-Yᵀ) = (Y*X-X*Y)ᵀ := by
    rw [Matrix.neg_mul,Matrix.mul_neg,transpose_sub,transpose_mul,transpose_mul]
    abel
  simp only [fastScore,h,transpose_transpose,add_comm]

theorem X_plus :
    X plus 469 = unpack (Q plus) firstTable := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact X00_positive
  · exact X01_positive
  · exact X02_positive
  · exact X10_positive
  · exact X11_positive
  · exact X12_positive
  · exact X20_positive
  · exact X21_positive
  · exact X22_positive

theorem X_minus :
    X minus (-469) = (unpack (Q minus) firstTable)ᵀ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact X00_negative
  · exact X10_negative
  · exact X20_negative
  · exact X01_negative
  · exact X11_negative
  · exact X21_negative
  · exact X02_negative
  · exact X12_negative
  · exact X22_negative

theorem Y_plus :
    Y plus 469 = unpack (Q plus) secondTable := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact Y00_positive
  · exact Y01_positive
  · exact Y02_positive
  · exact Y10_positive
  · exact Y11_positive
  · exact Y12_positive
  · exact Y20_positive
  · exact Y21_positive
  · exact Y22_positive

theorem Y_minus :
    Y minus (-469) = -(unpack (Q minus) secondTable)ᵀ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact Y00_negative
  · exact Y10_negative
  · exact Y20_negative
  · exact Y01_negative
  · exact Y11_negative
  · exact Y21_negative
  · exact Y02_negative
  · exact Y12_negative
  · exact Y22_negative

theorem score_plus : result plus 469 = scoreAt (Q plus) := by
  rw [result,X_plus,Y_plus,scoreAt]

theorem score_minus : result minus (-469) = scoreAt (Q minus) := by
  rw [result,X_minus,Y_minus,reversal,scoreAt]

theorem at_value {p : R} (h : p = productValue) :
    (scoreAt p).a = zeroPart ∧ (scoreAt p).b = linearPart := by
  subst p;exact evaluate

theorem pos : positive.p₀ = zeroPart ∧ positive.p₁ = linearPart := by
  rw [← plus_result.1,← plus_result.2,score_plus]
  exact at_value MarkerChecks.q_plus

theorem neg : negative.p₀ = zeroPart ∧ negative.p₁ = linearPart := by
  rw [← minus_result.1,← minus_result.2,score_minus]
  exact at_value MarkerChecks.q_minus

theorem polar : a = zeroPart ∧ b = linearPart := by
  rw [a,b,pos.1,pos.2,neg.1,neg.2,MarkerChecks.avg_self,MarkerChecks.avg_self]
  exact ⟨rfl,rfl⟩

end SU8.AssembleMarker
