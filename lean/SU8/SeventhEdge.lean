import SU8.SeventhEdgeSplit

/-! Undo the two rotations on the seventh axis. The control
on the first wire passes through the gate on the second wire. -/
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
def sector (t k : Circle) := rotZ t * (fx * rotZ k * fxᴴ)
def plus (t k : Circle) := sector (Reconstruct.flip t) (Reconstruct.flip k)
def edgeBasis (t k : Circle) := forkBasis (plus t k) (sector t k)
def edgeRight (t k : Circle) := common (plus t k) (sector t k)
def edgeAngle (t k : Circle) := psi (plus t k) (sector t k)

theorem sector_su (t k : Circle) : sector t k ∈ SU B :=
  su_mul (su_z t) (su_mul (su_mul su_fx (su_z k)) (su_adj su_fx))

theorem edge_exact (β t k : Circle) :
    let a := edgeBasis t k
    let b := edgeRight t k
    let c := edgeAngle t k
    a ∈ SU B ∧ b ∈ SU B ∧
      dual oneC (Reconstruct.flip β) * back (zz2 (Reconstruct.flip t) * (sy k)ᴴ) =
        tensor 1 a 1 * slab oneC (Reconstruct.flip β) c * tensor 1 b 1 := by
  have e : ∀ z, Reconstruct.flip (Reconstruct.flip z) = z := by
    intro z;apply Subtype.ext;simp [Reconstruct.flip]
  obtain ⟨ha,hb,hx,hy⟩ := fork_exact
    (sector_su (Reconstruct.flip t) (Reconstruct.flip k)) (sector_su t k)
  have g : zz2 (Reconstruct.flip t) * (sy k)ᴴ =
      (edgeBasis t k ⊗ₖ (1:Single)) * zz2 (edgeAngle t k) * (edgeRight t k ⊗ₖ (1:Single)) := by
    rw [sy,conjTranspose_mul,conjTranspose_mul,← zz_flip,tensor_adj,tensor_adj,
      conjTranspose_conjTranspose,conjTranspose_one]
    simp only [FinalEdge.both,FinalEdge.diag,FinalEdge.prod,← Matrix.mul_assoc fx,e]
    exact congrArg₂ FinalEdge.H hx hy
  refine ⟨ha,hb,?_⟩
  rw [g,← back_mul,← back_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,FinalEdge.across,
    Matrix.mul_assoc _ (dual oneC _),← spectator_comm,slab]
  rfl

variable {a b : Samples → Circle}

theorem sector_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => sector (a d) (b d)) :=
  x.rotZ.mul ((ControlledBasis.fx_cost.mul g.rotZ).mul ControlledBasis.fx_cost.adj)

theorem edgeBasis_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => edgeBasis (a d) (b d)) :=
  forkBasis_cost (sector_cost x.flipC g.flipC) (sector_cost x g)

theorem edgeRight_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => edgeRight (a d) (b d)) :=
  common_cost (sector_cost x.flipC g.flipC) (sector_cost x g)

theorem edgeAngle_cost (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => edgeAngle (a d) (b d)) :=
  psi_cost (sector_cost x.flipC g.flipC) (sector_cost x g)

end SU8.FinalSectors
