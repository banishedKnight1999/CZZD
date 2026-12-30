import SU8.BinaryLink
import SU8.AddressCost

/-! Amortized bit charges for the two generators, instruction arguments, routing,
the input parser and the binary gate image. -/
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
theorem setup_paid (h : Makes c g) : Paid (fun L p => (stages g L p).time) :=
  ((Paid.first h.1.2).add (Paid.next h.2.2)).add (Paid.const 1)

theorem arguments_paid (h : Makes c g) :
    Paid (fun L p => tokens (stages g L p).output) :=
  (setup_paid h).mono fun _ _ _ => stages_written _ _ _

theorem fee_paid (h : Makes c g) : Paid (fun L p => (stages g L p).output.fee) := by
  apply (((Paid.first c.reader.quasi).add (Paid.next c.core.sheet_quasi)).add
    (Paid.const 1)).mono
  intro L p _
  rw [stages_eq h,TwoPass.sheet,Sheet.fee]

theorem route_paid (h : Makes c g) : Paid (fun L p => (layoutOf g L p).steps) :=
  (((fee_paid h).scale 10).add (Paid.const 1)).mono fun _ _ _ => Wiring.draw_steps _ _ _

theorem net_paid (h : Makes c g) : Paid (fun L p => (network g L p).ticks) := by
  obtain ⟨A,e,u⟩ := c.quasi
  refine ⟨A,e,fun L p hp => ?_⟩
  change (network g L p).ticks ≤ _
  rw [network_eq h]
  exact (u _ _ hp).2

theorem base_paid : Paid (fun L _ => base L) := by
  apply (((Paid.sum.add (Paid.const 1)).scale 384).add (Paid.const 2)).mono
  intro L p _
  rw [base,rawSize]
  omega

theorem registers_paid : Paid (fun L p => UniformCompiler.ingress (L+p)) :=
  (Paid.sum.add (Paid.const 1)).scale 386

theorem image_paid (h : Makes c g) : Paid (fun L p => (image g L p).length) := by
  have t := net_paid h
  have a := t.add (Paid.const 1)
  apply ((((base_paid.add t).address a).scale 4).add (a.scale 4)).mono
  intro L p _
  apply (pack_bound _).trans
  rw [addressBits,add_mul,mul_assoc]

def parseCost (L : ℕ) := 2*L+128*(8*(L+1))

theorem input_paid : Paid (fun L _ => parseCost L) := by
  apply ((Paid.sum.add (Paid.const 1)).scale 1026).mono
  intro L p _
  rw [parseCost];omega

theorem packet_time (R : Reply.Input) :
    (ingress (packet R)).work = parseCost (packet R).length := by rw [ingress_eq];rfl

end SU8.Serial
