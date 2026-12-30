import SU8.BitAlgorithm

/-! The operational budget charges both the bit-level control interpreter and the
complete binary transcript. The same cost constants apply to every request. -/
open SU8.Generator SU8.BitCost
open SU8.BitNetwork (Quasi)
namespace SU8.Algorithm
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

open SU8.Net SU8.IndexBits SU8.Serial
variable {L p n : ℕ} {c : UniformCompiler.TwoPass} {g : GeneratorPair}
def countAll (g : GeneratorPair) (L p : ℕ) :=
  events g L p + (passes g L p).time + 4*(2*Nat.log 2 p+1)

def operations (g : GeneratorPair) (L p : ℕ) := bitCharge (countAll g L p)

theorem passes_paid (h : Makes c g) : Paid (fun L p => (passes g L p).time) :=
  ((setup_paid h).scale 32).mono fun L p _ => (passes_refine _ L p).2

theorem leader_paid : Paid (fun _ p => 4*(2*Nat.log 2 p+1)) := by
  apply (((Paid.sum.scale 2).add (Paid.const 1)).scale 4).mono
  intro L p _
  have := Nat.log_le_self 2 p
  omega

theorem count_paid (h : Makes c g) : Paid (countAll g) :=
  ((events_bound h).add (passes_paid h)).add leader_paid

theorem cost (h : Makes c g) : Paid (operations g) := charge_bound (count_paid h)

theorem short_input {A e D : ℕ} (hp : 1 ≤ p)
    (v : operations g L p ≤ fast A e (L+p)) (d : L ≤ D*p) :
    operations g L p ≤ fast (A*(D+1)*(Nat.log 2 (D+1)+2)^e) e p := by
  have b : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
  exact v.trans ((fast_mono A e b).trans (fast_scale _ _ (by omega) hp))

theorem short_packet {A e : ℕ} (hp : 1 ≤ p) (R : Reply.Input)
    (h : operations g (packet R).length p ≤ fast A e ((packet R).length+p)) :
    operations g (packet R).length p ≤
      fast (A*3*(Nat.log 2 3+2)^e) e (payload R+p) := by
  have t := (compact_bound R).2
  exact h.trans ((fast_mono _ _ (show (packet R).length+p ≤ 3*(payload R+p) by omega)).trans
    (fast_scale _ _ (by decide) (by omega)))

structure Accounted (g : GeneratorPair) (p : ℕ) (R : Reply.Input) : Prop where
  registers : Refines (passes g (packet R).length p) (stages g (packet R).length p)
  binary : lower g (packet R).length p = image g (packet R).length p
  accesses : Resources g p (packet R)
  allowance : events g (packet R).length p + (passes g (packet R).length p).time +
    4*(WireFormat.leader p).length ≤ operations g (packet R).length p

theorem accounted (g : GeneratorPair) (p : ℕ) (R : Reply.Input) : Accounted g p R := by
  refine ⟨passes_refine _ _ _,lower_eq _ _ _,resources _ _ _,?_⟩
  rw [WireFormat.leader_length]
  exact count_le _

end SU8.Algorithm
