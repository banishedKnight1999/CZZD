import SU8.MarkerSupports

/-! Evaluate the factored marker on the actual ordered Cartan
tuple for the two output blocks. This includes repeated eigenvalues. -/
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
def factor (d : Samples) := CompiledCartan.factor (outputPair d) (outputPair_special d)
def coefficients (d : Samples) := RegularShift.components ((factor d).pb * (factor d).lb)

theorem factor_ok (d : Samples) :
    (factor d).unit ∧ (factor d).value = outputPair d :=
  CompiledCartan.factor_ok (outputPair_special d)

theorem product_eq (d : Samples) : (factor d).pb * (factor d).lb = quatW (coefficients d) := by
  have a := (factor_ok d).1
  exact (RegularShift.components_ok (Sectors.su_mul a.2.2.2 a.2.1)).2

theorem coeff_cases (d : Samples) :
    Cases (coefficients d) ((factor d).z 0) ((factor d).z 1) ((factor d).z 2) := by
  let f := factor d
  have t : pairGate (Q1 d * (Q0 d)ᴴ) =
      (f.la ⊗ₖ f.lb) * central (f.z 0) (f.z 1) (f.z 2) * (f.pa ⊗ₖ f.pb) :=
    LeftFull.relative.trans (factor_ok d).2.symm
  have a := (factor_ok d).1
  obtain ⟨v,_,e,g⟩ := MarkCartan.marker_cases a.1 a.2.1 a.2.2.1 a.2.2.2 t (marker_zero d)
  have k : coefficients d = v := by
    rw [coefficients,e,RegularShift.quaternion_data]
  rw [k]
  exact g

theorem output_eq (d : Samples) :
    pairGate (Q1 d) = (factor d).value * pairGate (Q0 d) := by
  rw [(factor_ok d).2,outputPair,Matrix.mul_assoc,show (pairGate (Q0 d))ᴴ * pairGate (Q0 d) = 1
    from uu (Q0_ok d).1,Matrix.mul_one]

theorem factor_cost : Ok live factor :=
  CompiledCartan.factor_cost outputPair_cost outputPair_special

theorem coeff_cost : Ok live coefficients := by
  have a := CompiledCartan.data_cost factor_cost
  exact RegularShift.components_cost (a.snd.snd.snd.fst.mul a.snd.fst)

end SU8.SharedGate
