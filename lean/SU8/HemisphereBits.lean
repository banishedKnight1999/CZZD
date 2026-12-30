import SU8.PacketCost

/-! Accumulate the signed hemisphere choices by exclusive or.
No additional sign field is emitted at intermediate rows. -/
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
variable {g : Samples → QIS63}

theorem row_cost (h : Computed g) (i : Fin 9) :
    Bit (fun d => rowSign (g d) i) := by
  fin_cases i
  · have a := ((negative_cost (full_cost h.in1)).xor
      ((negative_cost (red_cost (h.v2.entry 0))).xor (negative_cost (red_cost (h.v3.entry 0)))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 1))).xor (negative_cost (red_cost (h.v3.entry 1))))).xor
      (((negative_cost (phase_cost (h.p23.entry 0))).xor
        (negative_cost (phase_cost (h.p13.entry 0)))).xor
        (negative_cost (phase_cost (h.p12.entry 0))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 2))).xor (negative_cost (red_cost (h.v3.entry 2))))).xor
      (((negative_cost (phase_cost (h.p23.entry 1))).xor
        (negative_cost (phase_cost (h.p13.entry 1)))).xor
        (negative_cost (phase_cost (h.p12.entry 1))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 3))).xor (negative_cost (red_cost (h.v3.entry 3))))).xor
      ((negative_cost (phase_cost (h.p23.entry 2))).xor
        (negative_cost (phase_cost (h.p12.entry 2))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 4))).xor (negative_cost (red_cost (h.v3.entry 4))))).xor
      (((negative_cost (phase_cost (h.p23.entry 3))).xor
        (negative_cost (phase_cost (h.p13.entry 2)))).xor
        (negative_cost (phase_cost (h.p12.entry 3))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 5))).xor (negative_cost (full_cost h.mid3)))).xor
      (((negative_cost (phase_cost (h.p23.entry 4))).xor
        (negative_cost (phase_cost (h.p13.entry 3)))).xor
        (negative_cost (phase_cost (h.p12.entry 4))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 6))).xor (negative_cost (phase_cost h.y6)))).xor
      ((negative_cost (phase_cost (h.p23.entry 5))).xor
        (negative_cost (phase_cost (h.p13.entry 4))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (Bit.low.xor
      ((negative_cost (red_cost (h.v2.entry 7))).xor (negative_cost (phase_cost h.y7)))).xor
      ((negative_cost (phase_cost (h.p23.entry 6))).xor
        (negative_cost (phase_cost (h.p13.entry 5))))
    simpa [rowSign,nCircle,nFull,nRed] using a
  · have a := (((negative_cost (phase_cost h.outY)).xor (negative_cost (phase_cost h.outZ))).xor
      ((negative_cost (full_cost h.out2)).xor (negative_cost (full_cost h.out3)))).xor
      (((negative_cost (phase_cost (h.p23.entry 7))).xor
        (negative_cost (phase_cost (h.p13.entry 6)))).xor
        (negative_cost (phase_cost (h.p12.entry 5))))
    simpa [rowSign,nCircle,nFull,nRed] using a

theorem parity_cost (h : Computed g) : Bit (fun d => parity (g d)) := by
  have f := row_cost h
  exact ((((f 8).xor (f 7)).xor (f 6)).xor Bit.low).xor
    (((((f 5).xor (f 4)).xor (f 3)).xor (f 2)).xor (f 1) |>.xor (f 0))

def WordCost (w : (d : Samples) → Code (digits d)) :=
  Bit (fun d => (w d).1) ∧ Packed (fun d => (w d).2)

theorem result_cost : WordCost result :=
  ⟨parity_cost exactValues_cost,packed_cost exactValues_cost⟩

end SU8.OutputCost
