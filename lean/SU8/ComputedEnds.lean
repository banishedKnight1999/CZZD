import SU8.SymmetricAxis
import SU8.SkewCosts

/-! Assemble C and D on the two sides of the first output block.
The second branch uses the same local gates and the single Y rotation. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U H : Single} {z : Circle}
open SU8.OutputBoundary SU8.SharedGate
def C₀ (d : Samples) := root (trim (firstG d))
def C₁ (d : Samples) := root (secondG d)
def D₀' (d : Samples) := root (endA d)
def D₁ (d : Samples) := root (endB d)
def leftEnd (d : Samples) := C₀ d ⊗ₖ C₁ d
def rightEnd (d : Samples) := D₀' d ⊗ₖ D₁ d
def block (d : Samples) := (leftEnd d)ᴴ * positive d * (rightEnd d)ᴴ
def deltaL (d : Samples) := delta (firstG d)

theorem C₀_ok (d : Samples) : C₀ d ∈ SU B := root_unit _
theorem C₁_ok (d : Samples) : C₁ d ∈ SU B := root_unit _
theorem D₀_ok (d : Samples) : D₀' d ∈ SU B := root_unit _
theorem D₁_ok (d : Samples) : D₁ d ∈ SU B := root_unit _
theorem leftEnd_ok (d : Samples) : leftEnd d ∈ SU P := tensor_su (C₀_ok d) (C₁_ok d)
theorem rightEnd_ok (d : Samples) : rightEnd d ∈ SU P := tensor_su (D₀_ok d) (D₁_ok d)
theorem block_ok (d : Samples) : block d ∈ SU P :=
  su_mul (su_mul (adj (leftEnd_ok d)) (positive_ok d)) (adj (rightEnd_ok d))

theorem first_congruence (d : Samples) : firstG d = C₀ d * y (deltaL d) * (C₀ d)ᵀ :=
  congruence (firstG_unit d) (C₀_ok d)
    (root_transpose (trim_unit (firstG_unit d)) (trim_symmetric _))
    (root_sq (trim_unit (firstG_unit d)))

theorem positive_eq (d : Samples) :
    positive d = leftEnd d * block d * rightEnd d := by
  rw [block,← Matrix.mul_assoc,← Matrix.mul_assoc,(uu (leftEnd_ok d)).right,Matrix.one_mul,
    Matrix.mul_assoc,show (rightEnd d)ᴴ * rightEnd d = 1 from uu (rightEnd_ok d),Matrix.mul_one]

theorem negative_eq (d : Samples) :
    negative d = leftEnd d * ((y (deltaL d) ⊗ₖ (1:Single)) * ((block d)ᵀ)ᴴ) * rightEnd d := by
  apply remove_congruences (output_pair d)
  · rw [leftEnd,transpose_tensor,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
      C₁,root_transpose (secondG_unit d) (secondG_sym d),root_sq (secondG_unit d),
      ← first_congruence]
  rw [rightEnd,transpose_tensor,← mul_kronecker_mul,D₀',D₁,
    root_transpose (endA_ok d).1 (endA_ok d).2,root_transpose (endB_ok d).1 (endB_ok d).2,
    root_sq (endA_ok d).1,root_sq (endB_ok d).1]

theorem C₀_cost : Ok live C₀ := root_cost (trim_cost firstG_cost)
theorem C₁_cost : Ok live C₁ := root_cost secondG_cost
theorem D₀_cost : Ok live D₀' := root_cost endA_cost
theorem D₁_cost : Ok live D₁ := root_cost endB_cost
theorem leftEnd_cost : Ok live leftEnd := C₀_cost.kron C₁_cost
theorem rightEnd_cost : Ok live rightEnd := D₀_cost.kron D₁_cost
theorem block_cost : Ok live block := (leftEnd_cost.adj.mul positive_cost).mul rightEnd_cost.adj
theorem deltaL_cost : Ok live deltaL := delta_cost firstG_cost

end SU8.OutputSplit
