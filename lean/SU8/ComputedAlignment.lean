import SU8.MeridianCosts
import SU8.CubicBlocks

/-! Restore the local factors on the input branch. Both witnesses
in the simultaneous alignment theorem are functions of the sample. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open SU8.CenterBridge SU8.FrameChoice SU8.RightLayers

def frameA (d : Samples) := (inputFactors d).paᴴ * freeBasis (herm d)
def frameR (d : Samples) := (inputFactors d).lb * spinor d * (inputFactors d).pb

theorem aligned_input (d : Samples) :
    RightAlignment.aligned ((newQ2 d)ᴴ * pairGate (Q3 d)) (frameA d) (frameR d) := by
  rw [corrected_relative,fixedPair,RegularShift.family_eq]
  obtain ⟨a,b,c⟩ := herm_ok d
  have u := (computed_factors d).1
  have v := free_su (herm d)
  have k := spectator_of_axis (instanceData d).s (column d) (valid_data d).unit v
    (free_diag a b c)
  have t := computed_bare d
  exact aligned_of_bare u.2.2.1 u.2.1 u.2.2.2 (product_data d) _ _ _ v t.2.2.1 k t.2.2.2

theorem frameA_cost : Ok live frameA :=
  (CompiledCartan.data_cost inputFactors_cost).snd.snd.fst.adj.mul (free_cost herm_cost)

theorem frameR_cost : Ok live frameR := by
  have u := CompiledCartan.data_cost inputFactors_cost
  exact (u.snd.fst.mul spinor_cost).mul u.snd.snd.snd.fst

end SU8.InputCubic
