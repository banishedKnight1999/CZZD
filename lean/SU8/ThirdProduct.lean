import SU8.CommonThird
import SU8.ThirdEquation

/-! The three native input layers in physical time order. The
third gate has no coupling between qubits one and three. -/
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
theorem through {L : Single} (hl : Un L) (A B D : Single) (u x z : Circle) :
    LastBlock.first (inFrame L x) * (((L * rotZ u) ⊗ₖ A) * zz2 z * (B ⊗ₖ D)) =
    ((L * rotZ u) ⊗ₖ A) * ((rotZ x ⊗ₖ rotZ oneC) * zz2 z * (B ⊗ₖ D)) := by
  rw [LastBlock.first,inFrame,rotZ_one]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    ← Matrix.mul_assoc _ L (rotZ u),Matrix.mul_assoc _ Lᴴ L,show Lᴴ * L = 1 from hl,Matrix.mul_one,
    Matrix.mul_assoc L,Sectors.z_comm x u,← Matrix.mul_assoc]

def leftA (d : Samples) := axisLeft d * rotZ (zeta (N d))
def leftB (d : Samples) := basisB (N d)
def layer3 (d : Samples) : Layer :=
  ⟨(axisRight d)ᴴ,rightB (N d),su_adj (free_su _),(Wc_form d).2.1,
    omega d,oneC,angleB (N d)⟩

theorem leftA_ok (d : Samples) : leftA d ∈ SU B :=
  Sectors.su_mul (free_su _) (su_z _)
theorem leftB_ok (d : Samples) : leftB d ∈ SU B := (Wc_form d).1

theorem first_branch (d : Samples) :
    (ER d)ᴴ * afterP d = (leftA d ⊗ₖ leftB d) * (layer3 d).pos := by
  rw [oppositeP,(Wc_form d).2.2,factor,axisLeft,through (un_of_su (free_su _))]
  rfl

theorem second_branch (d : Samples) :
    (ER d)ᴴ * afterM d = (leftA d ⊗ₖ leftB d) * (layer3 d).neg := by
  have h0 : Reconstruct.flip oneC = oneC := Subtype.ext (by simp [Reconstruct.flip,oneC])
  rw [oppositeM,(Wc_form d).2.2,factor,axisLeft,through (un_of_su (free_su _)),
    Layer.neg,show (layer3 d).y = oneC from rfl,h0]
  rfl

open SU8.GateRun (branchP branchM firstInput)
theorem threeP (d : Samples) :
    (ER d)ᴴ * branchP d =
      (leftA d ⊗ₖ leftB d) * (layer3 d).pos * (nextLayer d).pos * (firstInput d).pos := by
  rw [← afterP_eq,← Matrix.mul_assoc,first_branch,← Matrix.mul_assoc]

theorem threeM (d : Samples) :
    (ER d)ᴴ * branchM d =
      (leftA d ⊗ₖ leftB d) * (layer3 d).neg * (nextLayer d).neg * (firstInput d).neg := by
  rw [← afterM_eq,← Matrix.mul_assoc,second_branch,← Matrix.mul_assoc]

end SU8.ThirdLayer
