import SU8.GatherRows
import SU8.GlobalTolerance
import SU8.ExactParameters

/-! The word comes from the selected root and the fixed gate
schedule. All target unitaries compatible with the raw input share
the same word and the same rational upper bound. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.Emission SU8.Reply SU8.Encoding SU8.Budget

def result (d : Samples) : Code (digits d) := Rounding.encode (digits d) (exactValues d)
def value (d : Samples) := output (result d)
def error (d : Samples) := Encoding.bound (digits d) (asMatrix (rawInput d)) (value d)

theorem rounding_error (d : Samples) :
    F (value d-revisedMatrix d) ≤ geometricBound (digits d) := by
  have h := Rounding.rounded_distance (digits d) (exactValues d)
  rw [exactValues_eq] at h
  exact h

theorem guarantee (d : Samples) (U : Proxy.M 7) (hu : FixedProxy.certified U)
    (h : ‖asMatrix (rawInput d)-U‖ ≤ 1/2^(digits d+37)) :
    ‖value d-U‖ ≤ error d ∧ error d < 0.294 * eta (digits d) ∧
      error d < eta (digits d) :=
  Rounding.strong_verifier d.1.2.property h (V:=target d)
    (certified_proxy hu h).1.2.1 (gate_bound d) (rounding_error d)

theorem output_error (d : Samples) : error d < 0.294 * eta (digits d) ∧
    error d < eta (digits d) := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  exact (guarantee d U hu h).2

theorem verified (d : Samples) (T : Mat8)
    (h : ‖asMatrix (rawInput d)-T‖ ≤ 1/2^(digits d+37)) :
    ‖value d-T‖ ≤ error d := (verifier _ _ _ (value d) h).1

end SU8.CompilerRun
