import SU8.JointSectorRead
import SU8.SectorFinish

/-! The square root of the relative gate provides opposite
rotations and the same right factor for both eigenspaces. -/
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
def diff (X Y : Single) := X * Yᴴ
def forkBasis (X Y : Single) := axes (diff X Y) 0
def psi (X Y : Single) := sqrtPhase (PauliVector.phase (diff X Y))
def common (X Y : Single) := rotZ (psi X Y) * (forkBasis X Y)ᴴ * Y

theorem fork_exact (hx : X ∈ SU B) (hy : Y ∈ SU B) :
    let a := forkBasis X Y
    let b := common X Y
    let c := psi X Y
    a ∈ SU B ∧ b ∈ SU B ∧ X = a * rotZ c * b ∧ Y = a * rotZ (Reconstruct.flip c) * b := by
  let a := forkBasis X Y
  let c := psi X Y
  let w := PauliVector.phase (diff X Y)
  have h := su_mul hx (su_adj hy)
  have ha : a ∈ SU B := axes_special _ _
  have ha' : Un a := un_of_su ha
  have h' : aᴴ * (X * Yᴴ) * a = rotZ w := axes_rotation h 0
  have hc : rotZ c * rotZ c = rotZ w := half_ok w
  change a ∈ SU B ∧ rotZ c * aᴴ * Y ∈ SU B ∧ X = a * rotZ c * (rotZ c * aᴴ * Y) ∧
      Y = a * rotZ (Reconstruct.flip c) * (rotZ c * aᴴ * Y)
  refine ⟨ha,su_mul (su_mul (su_z c) (su_adj ha)) hy,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc a (rotZ c),hc,← h',
        ← Matrix.mul_assoc a (aᴴ * (X * Yᴴ)) a,← Matrix.mul_assoc a aᴴ,ha'.right,Matrix.one_mul,
        Matrix.mul_assoc _ a,ha'.right,Matrix.mul_one,Matrix.mul_assoc,
        show Yᴴ * Y = 1 from un_of_su hy,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc a (rotZ _),rotZ_inverse,
        Matrix.mul_one,ha'.right,Matrix.one_mul]

variable {a b : Samples → Single}
theorem forkBasis_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => forkBasis (a d) (b d)) :=
  axes_cost (x.mul g.adj) (Ok.zero live Single)

theorem psi_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => psi (a d) (b d)) :=
  Ok.sqrtPhase (selectable problem8) (PauliVector.phase_cost (x.mul g.adj))

theorem common_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => common (a d) (b d)) :=
  ((psi_cost x g).rotZ.mul (forkBasis_cost x g).adj).mul g

end SU8.FinalSectors
