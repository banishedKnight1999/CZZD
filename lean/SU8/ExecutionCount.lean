import SU8.ProgramSpace

/-! Input-independent execution counts are read from the binary header. The executor
consumes the full image, including both output lists. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
/-- Counts include the unary address width, three counts and every
bit of every instruction. Two memory probes and one write are made
per cell. Copying an output uses one probe and one write. -/
structure Traffic where
  stream : ℕ
  probes : ℕ
  writes : ℕ
  gates : ℕ

def traffic (b : List Bool) : Traffic :=
  let (w,t,x,y,_) := readHead b
  ⟨4*w+1+t*(2*w+4)+(x+y)*w,2*t+x+y,t+x+y,t⟩

def cycles (b : List Bool) :=
  let z := traffic b
  z.stream + z.probes + z.writes + z.gates

theorem traffic_eq (m : Machine (Address L)) :
    traffic (pack m) =
      ⟨(pack m).length,2*m.tape.length+m.message.length+m.report.length,
        m.ticks,m.tape.length⟩ := by
  have g : base L+m.ticks < 2^addressBits m := width_lt _
  rw [Machine.ticks] at g
  rw [traffic,pack_size]
  simp only [pack,readHead_spec (w:=addressBits m)
    (t:=m.tape.length) (x:=m.message.length) (y:=m.report.length)
    (by omega) (by omega) (by omega)]
  rfl

theorem cycles_le (m : Machine (Address L)) :
    cycles (pack m) ≤ 5*(pack m).length := by
  have a := ticks_le m
  rw [Machine.ticks] at a
  simp only [cycles,traffic_eq,Machine.ticks]
  omega

theorem memory_width (m : Machine (Address L)) :
    base L + m.tape.length < 2^addressBits m := by
  have g : base L+m.ticks < 2^addressBits m := width_lt _
  rw [Machine.ticks] at g
  omega

end SU8.Serial
