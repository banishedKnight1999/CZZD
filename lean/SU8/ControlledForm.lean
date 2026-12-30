import SU8.ThirdControlled

/-! Change to the two selected frames, factor the diagonal
blocks and restore the frames. -/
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

def diagonalPart (W : Pair) (L R : Single) :=
  (LastBlock.first L)ᴴ * W * LastBlock.first R

theorem diagonal_form (h : W ∈ SU P) (l : L ∈ SU B) (r : R ∈ SU B)
    (e : W * LastBlock.first (R*pauliZ*Rᴴ) * Wᴴ = LastBlock.first (L*pauliZ*Lᴴ)) :
    let N := diagonalPart W L R
    basisB N ∈ SU B ∧ rightB N ∈ SU B ∧
    W = ((L * rotZ (zeta N)) ⊗ₖ basisB N) * zz2 (angleB N) * (Rᴴ ⊗ₖ rightB N) := by
  have h₁ := f_su r
  have h₂ := f_su l
  rw [← f_conj,← f_conj] at e
  obtain ⟨a,b,g⟩ := fixed_block (Sectors.su_mul (Sectors.su_mul (su_adj h₂) h) h₁)
    (LastBlock.transport (un_of_su h) (un_of_su h₁) (un_of_su h₂) e)
  refine ⟨a,b,?_⟩
  let y := rightB (diagonalPart W L R)
  have g' : diagonalPart W L R =
      (rotZ (zeta (diagonalPart W L R)) ⊗ₖ basisB (diagonalPart W L R)) *
       zz2 (angleB (diagonalPart W L R)) * ((1:Single) ⊗ₖ y) := g
  exact (LastBlock.restore (un_of_su h₁) (un_of_su h₂) g').trans (by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ ((1:Single) ⊗ₖ y),f_adj]
    simp only [LastBlock.first,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rfl)

variable {D : Samples → Pair}

theorem zeta_cost (h : Ok live D) : Ok live (fun d => zeta (D d)) :=
  GateRun.detPhase_cost (ControlledBasis.part_cost h 0 0)
theorem plusL_cost (h : Ok live D) : Ok live (fun d => plusL (D d)) :=
  GateRun.remove_cost (zeta_cost h) (ControlledBasis.part_cost h 0 0)
theorem minusL_cost (h : Ok live D) : Ok live (fun d => minusL (D d)) :=
  GateRun.remove_cost (zeta_cost h).flipC (ControlledBasis.part_cost h 1 1)
theorem basisB_cost (h : Ok live D) : Ok live (fun d => basisB (D d)) :=
  FinalSectors.forkBasis_cost (plusL_cost h) (minusL_cost h)
theorem angleB_cost (h : Ok live D) : Ok live (fun d => angleB (D d)) :=
  FinalSectors.psi_cost (plusL_cost h) (minusL_cost h)
theorem rightB_cost (h : Ok live D) : Ok live (fun d => rightB (D d)) :=
  FinalSectors.common_cost (plusL_cost h) (minusL_cost h)

end SU8.ThirdLayer
