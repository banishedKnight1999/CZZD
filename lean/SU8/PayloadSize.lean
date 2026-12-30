import SU8.SerialResources

/-! Equivalence with the conventional sum of sign, numerator and denominator widths.
The bit bound holds for either length convention. -/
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
def components (q : ℚ) := width q.num.natAbs + width q.den + 1
def payload (R : Reply.Input) := ((entries R).map components).sum

theorem packed_size (v : List ℚ) :
    (v.flatMap packQ).length = 2*(v.map components).sum + v.length := by
  induction v with
  | nil => simp
  | cons q v ih =>
    rw [List.flatMap_cons,List.length_append,qlength,ih,List.map_cons,List.sum_cons,
      List.length_cons,components]
    omega

theorem packet_size (R : Reply.Input) :
    (packet R).length = 2*payload R + 128 := by
  have h : (entries R).length = 128 := List.length_ofFn
  rw [packet,packed_size,h,payload]

theorem components_bound (v : List ℚ) :
    3*v.length ≤ (v.map components).sum := by
  induction v with
  | nil => simp
  | cons q v ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,components]
    have := Generator.width_pos q.num.natAbs
    have := Generator.width_pos q.den
    omega

theorem compact_bound (R : Reply.Input) :
    payload R ≤ (packet R).length ∧ (packet R).length ≤ 3*payload R := by
  have g : 3*128 ≤ payload R := by
    have h := components_bound (entries R)
    rw [show (entries R).length = 128 from List.length_ofFn] at h
    exact h
  rw [packet_size]
  omega

theorem payload_cost {A e : ℕ} (hp : 1 ≤ p) (R : Reply.Input)
    (h : work g (packet R).length p ≤ fast A e ((packet R).length+p)) :
    work g (packet R).length p ≤
      fast (A*3*(Nat.log 2 3+2)^e) e (payload R+p) := by
  have t := (compact_bound R).2
  exact h.trans ((fast_mono _ _ (show (packet R).length+p ≤ 3*(payload R+p) by omega)).trans
    (fast_scale _ _ (by decide) (by omega)))

end SU8.Serial
