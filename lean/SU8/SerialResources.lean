import SU8.SerialCost

/-! Checks on the actual packet, generated code and memory addresses connect each
item in the bill to the same run. -/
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
structure Resources (g : GeneratorPair) (p : ℕ) (b : List Bool) : Prop where
  parser : (ingress b).rest = [] ∧ (ingress b).work = parseCost b.length
  data : (ingress b).value.length = rawSize b.length
  emitted : Written (stages g b.length p)
  indices : Wiring.Entries (events g b.length p) (stages g b.length p).output
    (Wiring.start _) (inputs b.length p)
  finalRows : Wiring.FitsAt (events g b.length p)
    (layoutOf g b.length p).buffer (layoutOf g b.length p).rows
  valid : (network g b.length p).valid
  addressing : addressBits (network g b.length p) ≤ width (events g b.length p)
  storage : base b.length + (network g b.length p).tape.length <
    2^addressBits (network g b.length p)
  consumed : (traffic (image g b.length p)).stream = (image g b.length p).length
  covered : events g b.length p ≤ work g b.length p

theorem resources (g : GeneratorPair) (p : ℕ) (R : Reply.Input) :
    Resources g p (packet R) := by
  let L := (packet R).length
  have a : UniformCompiler.ingress (L+p) ≤ events g L p := by
    unfold events setup
    dsimp only
    omega
  have d : (stages g L p).output.fee ≤ events g L p := by
    unfold events setup
    dsimp only
    omega
  have v := Wiring.entries_fit (stages g L p).output (inputs_eval L p 0)
    (by simpa only [Wiring.start,zero_add] using d) ((input_fit L p).pad a)
  refine ⟨⟨by rw [ingress_eq],packet_time R⟩,ingress_size R,stages_written _ _ _,
    v.1,v.2,?_,?_,memory_width _,?_,count_le _⟩
  · rw [network_build]
    exact (build_bounds _ _ _).1
  · apply width_mono
    unfold events runCost
    dsimp only
    omega
  rw [image,traffic_eq]

end SU8.Serial
