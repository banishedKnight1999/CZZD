import SU8.SharedDiagonal
import SU8.PhaseTestCosts
import SU8.SecondRotation

/-! The input compiler now returns two explicit layers. The
remaining pair obeys both conditions for the final plane adjustment. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
def testMatrix (d : Samples) :=
  let M := outer (initial d).layer (initial d).basis (branchM d)
  M * dual M
def change (d : Samples) := intertwiner (initial d).x (initial d).y (testMatrix d)
def firstInput (d : Samples) := (initial d).layer
def secondInput (d : Samples) : Layer :=
  let q := change d
  let p := initial d
  second (axes q 0) p.basis (axes_special q 0) (initial_ok d).special
    (firstAngle q p.y) (secondAngle p.phase) (splitAngle q)
def rotInput (d : Samples) := rotation (change d) (initial d).y

def remainP (d : Samples) := branchP d * ((secondInput d).pos * (firstInput d).pos)ᴴ
def remainM (d : Samples) := branchM d * ((secondInput d).neg * (firstInput d).neg)ᴴ

theorem change_ok (d : Samples) :
    change d ∈ SU B ∧ change d * (initial d).x = (initial d).y * change d ∧
    test (testMatrix d) (change d) = 0 :=
  intertwiner_ok (initial_ok d).x (initial_ok d).y (initial_ok d).same _

theorem rotInput_ok (d : Samples) : rotInput d ∈ SU B ∧ trace (rotInput d) = 0 :=
  rotation_ok (initial_ok d).y _

theorem two_spin (d : Samples) : (trace ((remainM d)ᴴ * dual (remainM d)ᴴ)).im = 0 :=
  second_spin (axes_special (change d) 0) (initial_ok d).special (firstInput d)
    (firstAngle (change d) (initial d).y) (secondAngle (initial d).phase) (splitAngle (change d))
    (branchM d) (split_eq (change_ok d).1) (change_ok d).2.2

theorem two_relative (d : Samples) : (remainP d)ᴴ * remainM d = rotInput d ⊗ₖ (1:Single) := by
  have h := initial_ok d
  have e := change_ok d
  have r := second_rel (axes_special (change d) 0) h.special (firstInput d)
    (firstAngle (change d) (initial d).y) (secondAngle (initial d).phase) (splitAngle (change d))
    (relative d)
  dsimp only [firstInput] at r
  rw [h.identify,split_action _ e.1 e.2.1,phase_action] at r
  conv at r => lhs; lhs; rhs; rw [← branch_pair]
  refine Eq.trans ?_ r
  simp only [remainP,remainM,secondInput,firstInput,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem remainP_ok (d : Samples) : remainP d ∈ SU P :=
  Sectors.su_mul (branchP_ok d) (adj (Sectors.su_mul (lp _) (lp _)))

theorem remainM_ok (d : Samples) : remainM d ∈ SU P :=
  Sectors.su_mul (branchM_ok d) (adj (Sectors.su_mul (ln _) (ln _)))

theorem returnP (d : Samples) :
    remainP d * ((secondInput d).pos * (firstInput d).pos) = branchP d := by
  rw [remainP,Matrix.mul_assoc,show (_ * _)ᴴ * (_ * _) = 1 from
    uu (Sectors.su_mul (lp (secondInput d)) (lp (firstInput d))),Matrix.mul_one]

theorem returnM (d : Samples) :
    remainM d * ((secondInput d).neg * (firstInput d).neg) = branchM d := by
  rw [remainM,Matrix.mul_assoc,show (_ * _)ᴴ * (_ * _) = 1 from
    uu (Sectors.su_mul (ln (secondInput d)) (ln (firstInput d))),Matrix.mul_one]

end SU8.GateRun
