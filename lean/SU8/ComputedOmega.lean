import SU8.OmegaStep
import SU8.MarkerCosts

/-! Both local factors and the spin-symmetric matrix are
functions of the same ordered decomposition of the output pair. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
open SU8.LeftBorder

def branches (j : Samples) :=
  selected (coefficients j) ((factor j).z 0) ((factor j).z 1) ((factor j).z 2) (coeff_cases j)
def firstG (j : Samples) := adjust (factor j).la (branches j).1 (factor j).pa
def secondG (j : Samples) := adjust (factor j).lb (branches j).2 (factor j).pb
def outA (j : Samples) := pairGate (Q0 j)
def outB (j : Samples) := pairGate (Q1 j)
def omega (j : Samples) := J * (outA j)ᵀ * (firstG j ⊗ₖ secondG j)ᴴ * outB j

theorem firstG_unit (j : Samples) : firstG j ∈ SU B :=
  adjust_unit (factor_ok j).1.1 (selected_ok (coeff_cases j)).1 (factor_ok j).1.2.2.1

theorem secondG_unit (j : Samples) : secondG j ∈ SU B :=
  adjust_unit (factor_ok j).1.2.1 (selected_ok (coeff_cases j)).2.1 (factor_ok j).1.2.2.2

theorem secondG_sym (j : Samples) : (secondG j)ᵀ = secondG j :=
  symmetric_lift (factor_ok j).1.2.2.2 (product_eq j) (selected_ok (coeff_cases j)).2.2.1

theorem omega_unit (j : Samples) : omega j ∈ SU P := by
  have a := tensor_su (firstG_unit j) (secondG_unit j)
  exact Sectors.su_mul (Sectors.su_mul (Sectors.su_mul jSU (su_trans (Q0_ok j).1)) (adj a))
    (Q1_ok j).1

theorem omega_sym (j : Samples) : omega j = RightLayers.dual (omega j) :=
  fit_symmetry (factor_ok j).1.1 (factor_ok j).1.2.1 (selected_ok (coeff_cases j))
    (R:=(factor j).pa) (S:=(factor j).pb) (output_eq j)

theorem branches_cost : Ok live branches := by
  have t := (CompiledCartan.data_cost factor_cost).snd.snd.snd.snd
  exact selected_cost coeff_cost (t.entry 0) (t.entry 1) (t.entry 2) coeff_cases

theorem firstG_cost : Ok live firstG := by
  have t := CompiledCartan.data_cost factor_cost
  exact adjust_cost t.fst branches_cost.fst t.snd.snd.fst

theorem secondG_cost : Ok live secondG := by
  have t := CompiledCartan.data_cost factor_cost
  exact adjust_cost t.snd.fst branches_cost.snd t.snd.snd.snd.fst

theorem outA_cost : Ok live outA := pair_cost Q0_cost
theorem outB_cost : Ok live outB := pair_cost Q1_cost

theorem omega_cost : Ok live omega := by
  have t := (pauliY_cost live).kron (pauliY_cost live)
  exact ((t.mul outA_cost.transpose).mul (firstG_cost.kron secondG_cost).adj).mul outB_cost

end SU8.SharedGate
