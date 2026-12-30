import SU8.SeventhProduct

/-! Each angle and local matrix returned for layers seven
and eight has a fixed algebraic circuit. -/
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
structure LastTwo.Computed (g : Samples → LastTwo) : Prop where
  F : Ok live (fun d => (g d).F)
  U : Ok live (fun d => (g d).U)
  V : Ok live (fun d => (g d).V)
  W : Ok live (fun d => (g d).W)
  u : Ok live (fun d => (g d).u)
  v : Ok live (fun d => (g d).v)
  w : Ok live (fun d => (g d).w)
  a : Ok live (fun d => (g d).a)
  b : Ok live (fun d => (g d).b)
  c : Ok live (fun d => (g d).c)
  h : Ok live (fun d => (g d).h)

variable {s e j : Samples → Circle} {a b : Samples → Single}

theorem lastTwo_cost (l : Ok live s) (m : Ok live e) (n : Ok live j) (x : Ok live a)
    (z : Ok live b) :
    LastTwo.Computed (fun d => lastTwo (s d) (e d) (j d) (a d) (b d)) := by
  have f := special_cost x
  have g := special_cost z
  have p := detPhase_cost x
  have q := detPhase_cost z
  have t := correction_cost f g
  exact ⟨ControlledBasis.fx_cost.mul (sigma_cost p q m).rotZ,output3_cost l f g,
    edgeBasis_cost t n,edgeRight_cost t n,alpha_cost p q,(halfC_cost l f g).flipC,gamma_cost p q m,
    (halfB_cost l f g).flipC,(beta_cost f g).flipC,edgeAngle_cost t n,
    (jointAngle_cost l f g).flipC⟩

end SU8.FinalSectors
