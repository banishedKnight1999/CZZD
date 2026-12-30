import SU8.BoundaryFactors
import SU8.OutputGateCosts

/-! Compute the two output branches from the shared diagonal.
After removing the selected coupling, the remaining local tensors give
the required conjugation formula. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
open SU8.GateRun SU8.SharedGate SU8.AdjustInput

def xiL (d : Samples) := xi (sharedOutput d) (etaR d)
def rL (d : Samples) := incline (sharedOutput d) (etaR d)
def tL (d : Samples) := tilt (sharedOutput d) (etaR d)
def zL (d : Samples) := pulse (sharedOutput d) (etaR d)
def EL (d : Samples) := gate (sharedOutput d) (etaR d)
def finalPair (d : Samples) := endPair (sharedOutput d) (etaR d)
def endA (d : Samples) := endGate (rowDir (finalPair d))
def endB (d : Samples) := endGate (columnDir (finalPair d))
def positive (d : Samples) := outA d * sharedZ d * (EL d)ᴴ
def negative (d : Samples) := outB d * sharedZ d * (EL d)ᴴ

theorem positive_ok (d : Samples) : positive d ∈ SU P :=
  Sectors.su_mul (Sectors.su_mul (Q0_ok d).1 (sharedZ_ok d)) (adj (gate_unit _ _))

theorem endA_ok (d : Samples) : endA d ∈ SU B ∧ (endA d)ᵀ = endA d :=
  endGate_ok (row_unit _)

theorem endB_ok (d : Samples) : endB d ∈ SU B ∧ (endB d)ᵀ = endB d := by
  obtain ⟨h,s,t⟩ := sharedOutput_ok d
  exact endGate_ok (second_unit (end_pure h s t (etaR d)) (uu (end_special h _)))

theorem output_pair (d : Samples) :
    negative d = (firstG d ⊗ₖ secondG d) * ((positive d)ᵀ)ᴴ * (endA d ⊗ₖ endB d) := by
  have h : J * (positive d)ᵀ * (firstG d ⊗ₖ secondG d)ᴴ * negative d = finalPair d :=
    spin_correct (outA d) (outB d) (firstG d ⊗ₖ secondG d) (nu d) (xiL d) (etaR d)
      (rL d) (tL d) (zL d)
  have g := undo_spin (positive_ok d) (tensor_su (firstG_unit d) (secondG_unit d)) h
  obtain ⟨a,s,t⟩ := sharedOutput_ok d
  rw [g,finalPair,split_pair a s t];rfl

theorem xiL_cost : Ok live xiL := xi_cost sharedOutput_cost etaR_cost
theorem rL_cost : Ok live rL := incline_cost sharedOutput_cost etaR_cost
theorem tL_cost : Ok live tL := tilt_cost sharedOutput_cost etaR_cost
theorem zL_cost : Ok live zL := pulse_cost sharedOutput_cost etaR_cost
theorem EL_cost : Ok live EL := gate_cost sharedOutput_cost etaR_cost
theorem finalPair_cost : Ok live finalPair := endPair_cost sharedOutput_cost etaR_cost
theorem endA_cost : Ok live endA :=
  (pauliY_cost live).mul (mat_cost (rowDir_cost finalPair_cost))
theorem endB_cost : Ok live endB :=
  (pauliY_cost live).mul (mat_cost (columnDir_cost finalPair_cost))
theorem positive_cost : Ok live positive := (outA_cost.mul sharedZ_cost).mul EL_cost.adj
theorem negative_cost : Ok live negative := (outB_cost.mul sharedZ_cost).mul EL_cost.adj

end SU8.OutputBoundary
