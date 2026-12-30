import SU8.EighthLayer

/-! Algebraic operations for the two control angles and the
common axis, including the scalar tests. -/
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

theorem symAngle_cost (h : Ok live a) : Ok live (fun d => symAngle (a d)) :=
  GateRun.double_cost (h.cell 0 1).re (h.cell 0 1).im

theorem beta_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => beta (a d) (b d)) :=
  symAngle_cost (h.adj.mul i)

theorem left_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => left (a d) (b d)) :=
  h.mul (beta_cost h i).rotZ

theorem right_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => right (a d) (b d)) :=
  i.mul (beta_cost h i).rotZ

theorem correction_cost (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => correction (a d) (b d)) :=
  symAngle_cost ((left_cost h i).adj.mul (right_cost h i).transpose.adj)

theorem n0_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => n0 (a d) (b d)) :=
  (left_cost h i).mul (correction_cost h i).rotZ

theorem relB_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => relB (a d) (b d)) :=
  (n0_cost h i).adj.mul ((right_cost h i).mul (correction_cost h i).rotZ.adj)

theorem relC_cost (h : Ok live a) (i : Ok live b) : Ok live (fun d => relC (a d) (b d)) :=
  (n0_cost h i).adj.mul ((right_cost h i).transpose.adj.mul (correction_cost h i).rotZ)

theorem localAngle_cost (h : Ok live a) : Ok live (fun d => localAngle (a d)) :=
  pitch_cost (Ok.oneC live) (mat_cost (normalized_cost (spinVec_cost h)))

theorem eighth_cost (l : Ok live m) (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => eighth (m d) (a d) (b d)) :=
  Ok.branch ((spinVec_cost h).eq (zero_cost live))
    (Ok.branch ((spinVec_cost i).eq (zero_cost live)) l.flipC (localAngle_cost i))
    (localAngle_cost h)

theorem readZ_cost (l : Ok live m) (h : Ok live a) : Ok live (fun d => readZ (m d) (a d)) :=
  ((l.rotY.frame.cov h).cell 0 0).argument

end SU8.FinalSectors
