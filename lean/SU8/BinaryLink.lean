import SU8.ProgramSpace
import SU8.RoutingLimit
import SU8.InstructionSize

/-! Two fixed patterns and a binary executor. Linkage uses only public sizes.
Running the resulting string on the input packet agrees with the two-stage plan. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
open SU8.Board SU8.UniformCompiler
open SU8.BitCost
open SU8.BitNetwork (Quasi)
variable {g : GeneratorPair} {c : TwoPass}
theorem input_fit (L p : ℕ) : Wiring.Fits (UniformCompiler.ingress (L+p)) (inputs L p) := by
  rw [Wiring.Fits,UniformCompiler.ingress]
  constructor
  · simp [inputs]
  intro i
  rw [get_input]
  split
  · cases keyAt i <;> simp only [feed,Wiring.fixed,Wiring.tab_size] <;> omega
  simp [Wiring.blank]

def stages (g : GeneratorPair) (L p : ℕ) :=
  Built.pipe (make g.read (L+p)) (make g.core p)

theorem stages_written (g : GeneratorPair) (L p : ℕ) : Written (stages g L p) :=
  (make_written _ _).pipe (make_written _ _)

theorem stages_eq (h : Makes c g) (L p : ℕ) :
    (stages g L p).output = c.sheet L p := by
  rw [stages,Built.pipe,h.1.1,h.2.1]
  rfl

def layoutOf (g : GeneratorPair) (L p : ℕ) :=
  Wiring.draw (stages g L p).output (Wiring.start _) (inputs L p)

def network (g : GeneratorPair) (L p : ℕ) :=
  let d := layoutOf g L p
  finish p d.buffer d.rows

theorem network_build (g : GeneratorPair) (L p : ℕ) :
    network g L p = build L p (stages g L p).output := by
  simp only [network,layoutOf,(Wiring.draw_eval _ _ _).1,(Wiring.draw_eval _ _ _).2]
  rfl

theorem network_eq (h : Makes c g) (L p : ℕ) :
    network g L p = c.compile L p := by
  rw [network_build,stages_eq h]
  rfl

def image (g : GeneratorPair) (L p : ℕ) := pack (network g L p)

def compile (g : GeneratorPair) (p : ℕ) (b : List Bool) : List Bool × List Bool :=
  execute (ingress b).value (image g b.length p)

theorem compile_eq (h : Makes c g) (R : Reply.Input) (p : ℕ) :
    compile g p (packet R) = c.run (packet R).length p (ports R) := by
  rw [compile,image,execute_spec (packet_supplies R)
    (by rw [network_build];exact (build_bounds _ _ _).1),network_eq h]
  rfl

end SU8.Serial
