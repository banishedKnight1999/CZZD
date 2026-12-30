import SU8.BinaryProgram

/-! Size of the actual binary executable, including counts, constants, every operand
address and both output lists. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
theorem pins_length (w : ℕ) (a : List (Pin (Address L))) :
    (putPins w a).length = a.length*w := by
  unfold putPins
  induction a with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,ih,putPin,WireFormat.binary_length,List.length_cons]
    ring

theorem tape_length (w : ℕ) (a : Tape (Address L)) :
    (putTape w a).length = a.length*(2*w+4) := by
  rw [putTape,← List.length_reverse (as:=a)]
  generalize a.reverse = t
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp only [putCell,putPin,List.length_append,WireFormat.binary_length,List.length_cons,
      List.length_nil]
    ring

theorem head_length (w t x y : ℕ) :
    (putHead w t x y).length = 4*w+1 := by
  simp only [putHead,List.length_append,List.length_cons,List.length_replicate,
    WireFormat.binary_length]
  omega

theorem pack_size (m : Machine (Address L)) :
    (pack m).length = 4*addressBits m+1 + m.tape.length*(2*addressBits m+4)
        + (m.message.length+m.report.length)*addressBits m := by
  simp only [pack,List.length_append,head_length,tape_length,pins_length]
  ring

theorem pack_bound (m : Machine (Address L)) :
    (pack m).length ≤ (4*addressBits m+4)*(m.ticks+1) := by
  rw [pack_size,Machine.ticks]
  nlinarith

theorem ticks_le (m : Machine (Address L)) : m.ticks ≤ (pack m).length := by
  have h : 1 ≤ addressBits m := width_pos _
  rw [pack_size,Machine.ticks]
  nlinarith [Nat.mul_le_mul_left (m.message.length+m.report.length) h]

end SU8.Serial
