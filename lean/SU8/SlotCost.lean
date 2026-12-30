import SU8.FieldPacking
import SU8.HemisphereBits

/-! Each numbered field inherits its integer circuit from the
corresponding local gate or activated edge. -/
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
open SU8.WireFormat
variable {w : (d : Samples) → Packets (digits d)}

theorem Packed.access (h : Packed w) (s : Slot) :
    Integer (fun d => (get (w d) s).val) := by
  cases s with
  | full i j => exact h.full i j
  | two i j => exact h.two i j
  | three i j => exact h.three i j
  | angle i => exact h.angles i 0
  | zz12 i => exact h.p12 i 0
  | zz13 i => exact h.p13 i 0
  | zz23 i => exact h.p23 i 0

theorem Packed.field (h : Packed w) (i : Fin 63) :
    Integer (fun d => (fields (w d) i).val) := h.access (slot i)

theorem emitted_field (i : Fin 63) :
    Integer (fun d => (fields (result d).2 i).val) := result_cost.2.field i

end SU8.OutputCost
