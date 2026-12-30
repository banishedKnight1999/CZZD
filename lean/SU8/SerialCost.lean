import SU8.LinkCost
import SU8.ExecutionCount

/-! The complete charge includes generation, scanning integer arguments, addressing,
reading the matrix, storing intermediate pins, the binary image and replay. -/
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
def setup (g : GeneratorPair) (L p : ℕ) :=
  let a := stages g L p
  1 + (L+p) + UniformCompiler.ingress (L+p) + a.time + tokens a.output +
    a.output.fee + (layoutOf g L p).steps

def runCost (g : GeneratorPair) (L p : ℕ) :=
  let m := network g L p
  let v := image g L p
  parseCost L + base L + m.ticks + v.length + cycles v

def events (g : GeneratorPair) (L p : ℕ) := setup g L p + runCost g L p

/-- Logarithmic-cost bit RAM. An address occupies one word.
We charge quadratic bit work for address arithmetic, including
pointer updates and incrementing counters. Long data registers
are streams of individual bits, not single RAM words. -/
def bitCharge (a : ℕ) := 256*(width a*(width a*a))

def work (g : GeneratorPair) (L p : ℕ) := bitCharge (events g L p)

theorem cycles_paid (h : Makes c g) :
    Paid (fun L p => cycles (image g L p)) :=
  ((image_paid h).scale 5).mono fun _ _ _ => cycles_le _

theorem setup_bound (h : Makes c g) : Paid (setup g) :=
  ((((((Paid.const 1).add Paid.sum).add registers_paid).add (setup_paid h)).add
    (arguments_paid h)).add (fee_paid h)).add (route_paid h)

theorem run_bound (h : Makes c g) : Paid (runCost g) :=
  (((input_paid.add base_paid).add (net_paid h)).add (image_paid h)).add (cycles_paid h)

theorem events_bound (h : Makes c g) : Paid (events g) :=
  (setup_bound h).add (run_bound h)

theorem charge_bound {f : ℕ → ℕ → ℕ} (h : Paid f) :
    Paid (fun L p => bitCharge (f L p)) :=
  (h.address (h.address h)).scale 256

theorem charged (h : Makes c g) : Paid (work g) := charge_bound (events_bound h)

theorem count_le (a : ℕ) : a ≤ bitCharge a := by
  have h (n : ℕ) : n ≤ width a*n := Nat.le_mul_of_pos_left _ (width_pos a)
  exact (h _).trans ((h _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)))

theorem fast_precision {A e D : ℕ} {g : GeneratorPair} (hp : 1 ≤ p)
    (v : work g L p ≤ fast A e (L+p)) (d : L ≤ D*p) :
    work g L p ≤ fast (A*(D+1)*(Nat.log 2 (D+1)+2)^e) e p := by
  have b : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
  exact v.trans ((fast_mono A e b).trans (fast_scale _ _ (by omega) hp))

end SU8.Serial
