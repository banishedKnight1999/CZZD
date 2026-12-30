import SU8.CubicCosts

/-! The cubic coefficients are computed from the regularized
Cartan factors. All five hypotheses of the projective root construction
hold for every admissible rational input. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open SU8.CompiledCartan
def instanceData (d : Samples) : Data :=
  let z := inputSetting d
  let v := inputFactors d
  ⟨scalarRow z.1,RegularShift.reCol z.2,RegularShift.imCol z.2,
    RegularShift.components (v.pb*v.lb)⟩

theorem valid_data (d : Samples) : Valid (instanceData d) := by
  obtain ⟨v,r⟩ := setting_ok d
  have w := (computed_factors d).1
  exact ⟨RegularShift.row_unit v,RegularShift.row_nonzero r,r.2,
    phase_common ((inputSetting d).2 0) ((inputSetting d).2 1) ((inputSetting d).2 2),
    (RegularShift.components_ok (Sectors.su_mul w.2.2.2 w.2.1)).1⟩

theorem product_data (d : Samples) :
    (inputFactors d).pb * (inputFactors d).lb = quatW (instanceData d).t := by
  have h := (computed_factors d).1
  exact (RegularShift.components_ok (Sectors.su_mul h.2.2.2 h.2.1)).2

theorem instanceData_cost : Ok live instanceData := by
  have z := inputSetting_cost
  have v := data_cost inputFactors_cost
  change Ok live (fun d => (instanceData d).fields)
  exact (RegularShift.row_cost z.fst).pair ((RegularShift.re_cost z.snd).pair
    ((RegularShift.im_cost z.snd).pair
      (RegularShift.components_cost (v.snd.snd.snd.fst.mul v.snd.fst))))

def angle (d : Samples) := direction (instanceData d) (valid_data d)

theorem angle_cost : Ok live angle := direction_cost instanceData_cost valid_data

theorem angle_ok (d : Samples) :
    (angle d).val.re^2+(angle d).val.im^2=1 ∧
      cubic (instanceData d) (angle d).val.re (angle d).val.im = 0 :=
  ⟨unit_direction (valid_data d),solves (valid_data d)⟩

end SU8.InputCubic
