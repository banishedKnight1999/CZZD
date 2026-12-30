import SU8.JointSectorRead
import SU8.SectorAngleCosts

/-! Read and halve both angles in the same coordinate frame. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalSectors
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U V W X Y F₀ F₁ : Single} {p q t r k u v : Circle}
variable {a b : Samples → Single} {m : Samples → Circle}

theorem jointAngle_cost (l : Ok live m) (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => jointAngle (m d) (a d) (b d)) :=
  eighth_cost l (relB_cost h i) (relC_cost h i)

theorem halfB_cost (l : Ok live m) (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => halfB (m d) (a d) (b d)) :=
  Ok.sqrtPhase (selectable problem8) (readZ_cost (jointAngle_cost l h i) (relB_cost h i))

theorem halfC_cost (l : Ok live m) (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => halfC (m d) (a d) (b d)) :=
  Ok.sqrtPhase (selectable problem8) (readZ_cost (jointAngle_cost l h i) (relC_cost h i))

theorem output3_cost (l : Ok live m) (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => output3 (m d) (a d) (b d)) :=
  (((n0_cost h i).mul (jointAngle_cost l h i).rotY.frame).mul (halfC_cost l h i).rotZ).mul
    (halfB_cost l h i).rotZ

end SU8.FinalSectors
