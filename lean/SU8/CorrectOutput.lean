import SU8.SelectionTrace
import SU8.FastOutput
import SU8.SignedInput
import SU8.WordOptimality

/-! Correctness of the computed output, from the selected root to
the supplied sign bit, the physical eight-layer matrix and its error
certificate. No disk, frame, polynomial or proxy is provided as input. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
structure Correct (d : Samples) (U : Proxy.M 7) : Prop where
  scan : scanTrace d
  layout : matrix8 (Rounding.nativePoint (result d)) = value d
  special : value d ∈ SU (Fin 8)
  rational : QMat (value d)
  post : F (value d - revisedMatrix d) < 0.26181 * eta (digits d)
  verifier : Certifies (digits d) (asMatrix (rawInput d)) U (result d)
  decode : ∀ tail, WireFormat.read (wordBits d ++ tail) = (some ⟨digits d,result d⟩,tail)
  length : (wordBits d).length = 63*digits d + 569 + 2*Nat.log 2 (digits d)
  check : (WireFormat.unsigned (evidence d):ℚ)/2^(digits d+44) =
    IntegerVerifier.check (rawInput d) (result d)
  reportSize : (evidence d).length = 44
  estimate : ‖value d - U‖ ≤ (OutputCost.certificate d:ℝ)
  strict : (OutputCost.certificate d:ℝ) < 0.263*eta (digits d)
  precision : (OutputCost.certificate d:ℝ) < eta (digits d)
  shared : ∀ T : Mat8, ‖asMatrix (rawInput d)-T‖ ≤ 1/2^(digits d+37) →
    ‖value d-T‖ ≤ (OutputCost.certificate d:ℝ)

theorem correct (d : Samples) (U : Proxy.M 7)
    (h : ‖asMatrix (rawInput d)-U‖ ≤ 1/2^(digits d+37)) : Correct d U := by
  have h₀ : ‖value d-U‖ ≤ (OutputCost.certificate d:ℝ) :=
    by rw [certificate_exact];exact verified d U h
  have h₁ : (OutputCost.certificate d:ℝ) < 0.263*eta (digits d) ∧
        (OutputCost.certificate d:ℝ) < eta (digits d) := by
    rw [certificate_exact]
    exact output_error d
  have u := Rounding.native_output (result d)
  have v := special_word (result d)
  have t := q_output (result d)
  have q := (rounding_error d).trans_lt (direct_rounding_bound _ d.1.2.property)
  refine ⟨scan_trace d,u,v,t,q,?_,WireFormat.read_write d.1.2.property (result d),
    WireFormat.write_length _,evidence_decodes d,WireFormat.binary_length _ _,h₀,h₁.1,h₁.2,?_⟩
  · obtain ⟨z,hz⟩ := q_energy (asMatrix (rawInput d)) (result d)
    exact ⟨⟨_,u⟩,v,t,⟨z,hz,(integer_iff _ _ _ hz).mp (output_error d).2⟩,
      OutputCost.certificate d,certificate_exact d,h₀,h₁.2⟩
  intro T ht
  rw [certificate_exact]
  exact verified _ _ ht

end SU8.EndToEnd
