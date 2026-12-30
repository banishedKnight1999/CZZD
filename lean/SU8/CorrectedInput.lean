import SU8.SettingTests

/-! The regular input pair differs from the original in just
one SU(4) branch. This construction is pointwise and quantitative. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Fiber SU8.CenterBridge SU8.Word SU8.Reconstruct SU8.ExteriorPhase
open scoped Kronecker
open SU8.RegularShift SU8.CompiledCartan SU8.Cartan SU8.RightAlignment SU8.Encoding

def inputFactors (d : Samples) := CompiledCartan.factor (inputPair d) (inputPair_special d)
def inputSetting (d : Samples) :=
  regularize (delta (digits d)) (delta_scale (digits d)) (prepared (inputFactors d))
def fixedPair (d : Samples) := realize (inputFactors d) (inputSetting d)
def newQ2 (d : Samples) := pairGate (Q3 d) * (fixedPair d)ᴴ
def revisedBlock (d : Samples) := (v0 d).val • newQ2 d
def revisedGate (d : Samples) := combineBlocks d (revisedBlock d)

theorem computed_factors (d : Samples) :
    (inputFactors d).unit ∧ (inputFactors d).value = inputPair d :=
  factor_ok (inputPair_special d)

theorem setting_ok (d : Samples) : Valid (inputSetting d) ∧ Ready (inputSetting d) :=
  regularized (delta_scale _) (rotor_ok (computed_factors d).1).1

theorem fixedPair_unit (d : Samples) : fixedPair d ∈ SU P :=
  realize_special (computed_factors d).1 (setting_ok d).1

theorem newQ2_unit (d : Samples) : newQ2 d ∈ SU P :=
  Sectors.su_mul (Q3_ok d).1 (Sectors.su_adj (fixedPair_unit d))

theorem corrected_relative (d : Samples) : (newQ2 d)ᴴ * pairGate (Q3 d) = fixedPair d := by
  rw [newQ2,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    show (pairGate (Q3 d))ᴴ * pairGate (Q3 d)=1 from Sectors.un_of_su (Q3_ok d).1,Matrix.mul_one]

theorem corrected_good (d : Samples) : good ((newQ2 d)ᴴ * pairGate (Q3 d)) := by
  rw [corrected_relative]
  exact realize_good (computed_factors d).1 (setting_ok d).1 (setting_ok d).2

theorem original_pair (d : Samples) :
    pairGate (Q3 d) * (inputPair d)ᴴ = pairGate (Q2 d) := by
  rw [inputPair,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    (Sectors.un_of_su (Q3_ok d).1).right,Matrix.one_mul]

theorem unchanged (d : Samples) (h : Ready (prepared (inputFactors d))) :
    newQ2 d = pairGate (Q2 d) := by
  rw [newQ2,fixedPair,inputSetting,regularize,if_pos h,realize_prepared (computed_factors d).1,
    (computed_factors d).2,original_pair]

theorem corrected_error (d : Samples) :
    Encoding.F (newQ2 d - pairGate (Q2 d)) < 249/16777216 * Budget.eta (digits d) := by
  rw [newQ2,← original_pair d,← Matrix.mul_sub,F_left (Sectors.un_of_su (Q3_ok d).1),
    adj_error,← (computed_factors d).2]
  exact relative_error (digits d) (computed_factors d).1

theorem inputFactors_cost : Ok live inputFactors :=
  CompiledCartan.factor_cost inputPair_cost inputPair_special

theorem inputSetting_cost : Ok live inputSetting := regularize_cost (prepared_cost inputFactors_cost)
theorem fixedPair_cost : Ok live fixedPair := realize_cost inputFactors_cost inputSetting_cost
theorem newQ2_cost : Ok live newQ2 := (pair_cost Q3_cost).mul fixedPair_cost.adj
theorem revisedBlock_cost : Ok live revisedBlock := newQ2_cost.scale v0_cost.val

end SU8.CompilerRun
