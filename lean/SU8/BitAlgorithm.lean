import SU8.ControlSimulation
import SU8.PayloadSize

/-! One bit string supplies the precision and matrix. The same finite pair generates
the wiring and the binary image at all sizes. -/
open SU8.Generator SU8.BitCost
open SU8.BitNetwork (Quasi)
namespace SU8.Algorithm
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

open SU8.Net SU8.IndexBits SU8.Serial
variable {L p n : ℕ} {c : UniformCompiler.TwoPass} {g : GeneratorPair}
def request (p : ℕ) (R : Reply.Input) := WireFormat.leader p ++ packet R

def wire (g : GeneratorPair) (L p : ℕ) : Machine (Address L) :=
  let d := Wiring.draw (passes g L p).output (Wiring.start _) (UniformCompiler.inputs L p)
  UniformCompiler.finish p d.buffer d.rows

def lower (g : GeneratorPair) (L p : ℕ) := pack (wire g L p)

def compiler (g : GeneratorPair) (b : List Bool) :=
  let (p,z) := WireFormat.parseLeader b
  execute (ingress z).value (lower g z.length p)

theorem passes_refine (g : GeneratorPair) (L p : ℕ) : Refines (passes g L p) (stages g L p) :=
  (generate_refines _ _).pipe (generate_refines _ _)

theorem wire_eq (g : GeneratorPair) (L p : ℕ) :
    wire g L p = network g L p := by
  rw [wire,(passes_refine _ _ _).1];rfl

theorem lower_eq (g : GeneratorPair) (L p : ℕ) :
    lower g L p = image g L p := by rw [lower,wire_eq];rfl

theorem binary_eq (g : GeneratorPair) (hp : 1 ≤ p) (R : Reply.Input) :
    compiler g (request p R) = Serial.compile g p (packet R) := by
  simp only [compiler,request,WireFormat.read_leader hp,lower_eq]
  rfl

theorem words (h : Makes c g) (hp : 1 ≤ p) (R : Reply.Input) :
    compiler g (request p R) = c.run (packet R).length p (ports R) :=
  (binary_eq g hp R).trans (compile_eq h R p)

theorem length (p : ℕ) (R : Reply.Input) :
    (request p R).length = 2*Nat.log 2 p+1+(packet R).length := by
  rw [request,List.length_append,WireFormat.leader_length]

end SU8.Algorithm
