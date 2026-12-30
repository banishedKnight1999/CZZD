import SU8.MarkerColumns
import SU8.SparseMarker

/-! Three-column tests after evaluating the marker in the cubic
algebra. The leading factor is restored at its declared input degree. -/
open SU8.PackedLane SU8.PackedCubic SU8.PackedFactors SU8.MarkerValues
open SU8.ResidueData SU8.CubicRing SU8.SparseMarker
noncomputable section
namespace SU8.MarkerChecks
set_option maxHeartbeats 11000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 1100

theorem half_base : (505 : D) * 2 = 1 := by
  apply PackedLane.Word.ext
  decide +kernel

theorem half_cubic : (505 : R) * 2 = 1 := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg (emb relation) half_base

theorem avg_self (x : R) : avg x x = x := by
  rw [avg,← two_mul,← mul_assoc,half_cubic,one_mul]

theorem q_plus : SparseMarker.Q plus = productValue := by
  apply same_eq
  unfold same
  decide +kernel

theorem q_minus : SparseMarker.Q minus = productValue := by
  apply same_eq
  unfold same
  decide +kernel

theorem checkLinear : b₃^34 * fastNorm linearPart = word T1 (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel

theorem checkConstant : b₃^36 * fastNorm zeroPart = word T0 (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel

theorem checkProjection :
    b₃^72 * fastNorm (zeroPart^2-productValue*linearPart^2) = word Pi0 (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel

end SU8.MarkerChecks
