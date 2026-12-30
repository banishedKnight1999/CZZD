import SU8.BalancedRotation
import SU8.ControlledForm

/-! Place a common gate between the two opposite rotations.
It transports the original input axis to the same output axis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
open SU8.LastBlock (f_mul f_adj f_su f_conj)
variable {W : Pair} {L R : Single}

def omega (d : Samples) := halfAngle (aCos d) (aSin d)
def axisLeft (d : Samples) := freeBasis (thirdAxis d)
def axisRight (d : Samples) := freeBasis (axisB d)
def factor (d : Samples) (x : Circle) := LastBlock.first (inFrame (axisLeft d) x)
def Wc (d : Samples) := factor d (omega d) * innerM d
def N (d : Samples) := diagonalPart (Wc d) (axisLeft d) (axisRight d)

theorem axisLeft_eq (d : Samples) :
    thirdAxis d = axisLeft d * pauliZ * (axisLeft d)ᴴ :=
  let h := (axis_pair d).1
  free_eq h.1.1 (axis_un h) h.1.2

theorem axisRight_eq (d : Samples) :
    axisB d = axisRight d * pauliZ * (axisRight d)ᴴ :=
  let h := axisB_ok d
  free_eq h.1.1 (axis_un h) h.1.2

theorem factor_ok (d : Samples) (x : Circle) : factor d x ∈ SU P :=
  f_su (inFrame_unit (free_su _) x)

theorem Wc_ok (d : Samples) : Wc d ∈ SU P :=
  Sectors.su_mul (factor_ok d _) (innerM_ok d)

theorem Wc_transport (d : Samples) :
    Wc d * LastBlock.first (axisB d) * (Wc d)ᴴ = LastBlock.first (thirdAxis d) := by
  have p : factor d (omega d) * LastBlock.first (thirdAxis d) =
      LastBlock.first (thirdAxis d) * factor d (omega d) := by
    rw [factor,f_mul,f_mul,axisLeft_eq,axisLeft,inFrame_comm (un_of_su (free_su _))]
  have e : innerM d * LastBlock.first (axisB d) * (innerM d)ᴴ =
      LastBlock.first (thirdAxis d) := (axis_pair d).2
  rw [Wc,conjTranspose_mul,Matrix.mul_assoc _ (innerM d),← Matrix.mul_assoc,
    Matrix.mul_assoc (factor d _) (_ * _) (innerM d)ᴴ,e,p,Matrix.mul_assoc,
    (un_of_su (factor_ok _ _)).right,Matrix.mul_one]

theorem Wc_form (d : Samples) :
    basisB (N d) ∈ SU B ∧ rightB (N d) ∈ SU B ∧
    Wc d = ((axisLeft d * rotZ (zeta (N d))) ⊗ₖ basisB (N d)) *
      zz2 (angleB (N d)) * ((axisRight d)ᴴ ⊗ₖ rightB (N d)) := by
  have t := Wc_transport d
  rw [axisLeft_eq,axisRight_eq] at t
  exact diagonal_form (Wc_ok d) (free_su _) (free_su _) t

theorem oppositeP (d : Samples) :
    (ER d)ᴴ * afterP d = factor d (omega d) * Wc d := by
  have t := half_angle_ok (angle_ok d) (axis_pair d).1
  rw [after_relation,← Matrix.mul_assoc,Wc,← Matrix.mul_assoc]
  change innerM d * LastBlock.first _ = _ * innerM d
  rw [transport_turn (un_of_su (innerM_ok d)) (axis_pair d).2,← t,factor,f_mul]
  rfl

theorem oppositeM (d : Samples) :
    (ER d)ᴴ * afterM d = factor d (Reconstruct.flip (omega d)) * Wc d := by
  rw [Wc,← Matrix.mul_assoc,factor,factor,f_mul,axisLeft,inverse_frame (un_of_su (free_su _)),
    first_one,Matrix.one_mul]
  rfl

end SU8.ThirdLayer
