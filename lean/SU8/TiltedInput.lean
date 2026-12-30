import SU8.TiltAxis
import SU8.PlaneCosts
import SU8.RightInner

/-! The adjusted second layer leaves a common axis on the
first spectator and a single correlation term on the second. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.AdjustInput
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.RightPlane
variable {Q r : Single}
def normalAt (j : Samples) := BellOrder.normal (remainM j) (remainM_ok j)
def theta (j : Samples) := offset (rotInput j) (normalAt j)
def base (j : Samples) := baseRot (rotInput j) (normalAt j)
def rawAxis (j : Samples) := moved (rotInput j) (normalAt j)
def axisB (j : Samples) := before (rotInput j) (normalAt j)
def aCos (j : Samples) := cosine (base j)
def aSin (j : Samples) := -(sine (base j))

def axisD (j : Samples) := BellOrder.corr (remainM j) (remainM_ok j)
def vectorV (j : Samples) := BellOrder.vectorAt (remainM j) (remainM_ok j) (rawAxis j)
def vectorW (j : Samples) := BellOrder.otherAt (remainM j) (remainM_ok j) (rawAxis j)

def nextLayer (j : Samples) := tilted (secondInput j) (theta j)
def afterP (j : Samples) := remainP j * (rotZ (theta j) ⊗ₖ (1:Single))
def afterM (j : Samples) := remainM j * ((rotZ (theta j))ᴴ ⊗ₖ (1:Single))

theorem axisB_ok (j : Samples) : Axis (axisB j) := before_axis _ _
theorem angle_ok (j : Samples) : aCos j ^ 2 + aSin j ^ 2 = 1 :=
  before_angle (rotInput_ok j).1 _

theorem afterM_ok (j : Samples) : afterM j ∈ SU P :=
  Sectors.su_mul (remainM_ok j) (tensor_su (adj (zu _)) (SU B).one_mem)

theorem after_relation (j : Samples) :
    afterP j = afterM j * (RightTilt.turn (aCos j) (aSin j) (axisB j) ⊗ₖ (1:Single)) :=
  RightTilt.tilted_pair (uu (remainM_ok j)) (two_relative j) (theta j)
    (adjusted_turn (rotInput_ok j).1 (normalAt j))

theorem transport_ok (j : Samples) :
    Vec (vectorV j) ∧ Axis (axisD j) ∧ Vec (vectorW j) ∧ trace (vectorV j * axisD j) = 0 ∧
      afterM j * (axisB j ⊗ₖ (1:Single)) * (afterM j)ᴴ =
      (vectorV j ⊗ₖ (1:Single)) + axisD j ⊗ₖ vectorW j := by
  have v : Vec (normalAt j) := (BellOrder.normal_axis (remainM_ok j)).1
  have p := moved_orthogonal (rotInput_ok j).1 v
  have h := BellOrder.transport (remainM_ok j) (two_spin j) (along_axis _ _) p
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  have a : cov (rotZ (theta j)) (axisB j) = rawAxis j := moved_frame _ _
  rw [afterM,RightTilt.tilted_axis,a]
  exact h.2.2.2.2

theorem afterP_eq (j : Samples) :
    afterP j * ((nextLayer j).pos * (firstInput j).pos) = branchP j := by
  rw [nextLayer,afterP,tilted_pos,Matrix.mul_assoc ((rotZ (theta j))ᴴ ⊗ₖ (1:Single)),
    Matrix.mul_assoc (remainP j),← Matrix.mul_assoc (rotZ (theta j) ⊗ₖ (1:Single)),
    ← mul_kronecker_mul,(z_unit _).right,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,returnP]

theorem afterM_eq (j : Samples) :
    afterM j * ((nextLayer j).neg * (firstInput j).neg) = branchM j := by
  rw [nextLayer,afterM,tilted_neg,Matrix.mul_assoc (rotZ (theta j) ⊗ₖ (1:Single)),
    Matrix.mul_assoc (remainM j),← Matrix.mul_assoc ((rotZ (theta j))ᴴ ⊗ₖ (1:Single)),
    ← mul_kronecker_mul,show (rotZ (theta j))ᴴ*rotZ (theta j)=1 from z_unit (theta j),
    Matrix.one_mul,one_kronecker_one,Matrix.one_mul,returnM]

end SU8.AdjustInput
