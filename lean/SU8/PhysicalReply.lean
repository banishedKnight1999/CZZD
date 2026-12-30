import SU8.BoundedProgram
import SU8.CircuitTheorem

/-! The first output string encodes the native circuit.
The second encodes a rational upper bound on its error. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Net SU8.BitCost

abbrev Strs := List Bool × List Bool

def readCertificate (p : ℕ) (r : List Bool) : ℚ :=
  (WireFormat.unsigned r : ℚ) / 2^(p+44)

def Verified (p : ℕ) (s : Strs) (R : Input) (U : Proxy.M 7) :=
  ∃ w : Code p,
    s.1 = WireFormat.write w ∧
    (∀ tail, WireFormat.read (s.1 ++ tail) = (some ⟨p,w⟩,tail)) ∧
    s.1.length = 63*p+569+2*Nat.log 2 p ∧ s.2.length = 44 ∧
    let W := matrix8 (Rounding.nativePoint w)
    let b := readCertificate p s.2
    b = IntegerVerifier.check R w ∧ W ∈ SU (Fin 8) ∧ QMat W ∧
    Certifies p (asMatrix R) U w ∧ ‖W-U‖ ≤ (b:ℝ) ∧
    (b:ℝ) < 0.294 * eta p ∧ (b:ℝ) < eta p ∧
    (∀ T : Mat8, ‖asMatrix R - T‖ ≤ 1/2^(p+37) → ‖W-T‖ ≤ (b:ℝ))

theorem reply (d : Samples) (U : Proxy.M 7) (c : Correct d U) :
    Verified (digits d) (wordBits d,evidence d) (rawInput d) U := by
  refine ⟨result d,rfl,c.decode,c.length,c.reportSize,c.check,?_⟩
  have t : readCertificate (digits d) (evidence d) = OutputCost.certificate d :=
    evidence_decodes d
  dsimp only
  rw [c.layout,t]
  exact ⟨c.special,c.rational,c.verifier,c.estimate,c.strict,c.precision,c.shared⟩

theorem verify_port {i : Sizes} {m : Machine (Address i.1)} (g : Implements i m)
    (R : Input) (U : Proxy.M 7) (hl : fitsInput i.1 R) (hu : Uᴴ*U=1) (hd : U.det=1)
    (hin : ‖asMatrix R-U‖ ≤ 1/2^(i.2.val+37)) :
    Verified i.2.val (m.exec (ports R)) R U := by
  let x : Sample i := ⟨R,hl,U,⟨hu,hd⟩,hin⟩
  change Verified i.2.val (m.exec (ports x.val)) x.val U
  rw [g.2 x]
  exact reply ⟨i,x⟩ U (correct ⟨i,x⟩ U hin)

end SU8.EndToEnd
