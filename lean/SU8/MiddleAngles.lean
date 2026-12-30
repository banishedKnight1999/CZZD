import SU8.MiddleRoots

/-! The linked sign convention for the middle two couplings
reproduces all four eigenphases in computational order. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

open SU8.Reconstruct SU8.Word SU8.CenterBridge

def centerP (d : Samples) :=
  Reconstruct.times quarter (Reconstruct.flip (Reconstruct.times (centralRoot d 0) (centralRoot d 1)))

def centerQ (d : Samples) :=
  Reconstruct.times (centralRoot d 1) (Reconstruct.flip (centralRoot d 0))

theorem centerP_cost : Ok live centerP :=
  quarter_cost.timesC ((central_root_cost 0).timesC (central_root_cost 1)).flipC

theorem centerQ_cost : Ok live centerQ :=
  (central_root_cost 1).timesC (central_root_cost 0).flipC

theorem Reference.pairs {d : Samples} (r : Reference d) (k : Word.P) :
    paired (centerP d) (centerQ d) k = quarter.val * conj (phasesOf r.u k) := by
  let a := centralRoot d 0
  let b := centralRoot d 1
  have h : (centerP d).val * (centerQ d).val = quarter.val * conj (cis r.u.a) := by
    change quarter.val * conj (a.val*b.val) * (b.val*conj a.val) =
      quarter.val * conj (cis (Ang r.u 0))
    rw [← r.half 0, map_mul, map_mul]
    change _ = quarter.val * (conj a.val * conj a.val)
    linear_combination quarter.val * (conj a.val)^2 * conj_unit b
  have g : (centerP d).val * conj (centerQ d).val = quarter.val * conj (cis r.u.b) := by
    change quarter.val * conj (a.val*b.val) * conj (b.val*conj a.val) =
      quarter.val * conj (cis (Ang r.u 1))
    rw [← r.half 1, map_mul, map_mul, map_mul,starRingEnd_self_apply]
    change _ = quarter.val * (conj b.val * conj b.val)
    linear_combination quarter.val * (conj b.val)^2 * conj_unit a
  rcases k with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [paired,branch,Word.pick,Complex.star_def]
  · exact h
  · exact g
  · change _ = quarter.val * conj (cis r.u.c)
    rw [complementary_quarter _ _ r.bc,← g,map_mul,starRingEnd_self_apply]
  · change _ = quarter.val * conj (cis r.u.d)
    rw [complementary_quarter _ _ r.ad,← h,map_mul]

end SU8.CompilerRun
