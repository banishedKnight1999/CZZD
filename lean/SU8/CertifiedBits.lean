import SU8.SerializedCost
import SU8.RootWork

/-! The very same word and input are used in the verifier. The
certificate is sent separately as the numerator over the public grid. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.OutputCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.CompilerRun SU8.Emission SU8.Encoding SU8.PhysicalAudit
open SU8.Rounding hiding digits
open SU8.Budget SU8.Reconstruct
open scoped Classical
variable {m n : ℕ}
open SU8.VerificationCost SU8.IntegerVerifier SU8.Reply

def code : ∀ i, problem8.In i → Code (prec i) := fun i x => result ⟨i,x⟩

theorem available : Printable problem8 prec code :=
  let h := result_cost.2
  ⟨result_cost.1,h.full,h.two,h.three,h.angles,h.p12,h.p13,h.p23⟩

def report (d : Samples) := numerator (rawInput d) (result d)
def certificate (d : Samples) := check (rawInput d) (result d)

theorem report_value (d : Samples) :
    (report d:ℚ) / 2^(digits d+44) = certificate d :=
  fraction _ _

theorem certificate_exact (d : Samples) : (certificate d:ℝ) = error d := check_eq _ _

theorem report_small (d : Samples) : report d < 2^44 := by
  have h := (output_error d).2
  rw [← certificate_exact,← report_value,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_ofNat,eta,pow_add,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm (2^digits d:ℝ) (2^44:ℝ),mul_lt_mul_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

theorem report_cost : N problem8 (fun i x => report ⟨i,x⟩) :=
  available.dyadic prec_linear grid_reads

def combined : Banks problem8 := fun i =>
  outputBank result i ∪ register (fun x => report ⟨i,x⟩)

theorem combined_cost : Can problem8 combined :=
  result_cost.build.both report_cost.build

end SU8.OutputCost
