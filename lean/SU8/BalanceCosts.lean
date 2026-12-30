import SU8.BalancedSectors

/-! Compute the sectors of the actual regularized relative
matrix and retain the two trace-normalized rotations. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
variable {H : Samples → Pair} {U V : Samples → Single} {l : Samples → Layer}

theorem prep_cost (k : Ok live l) (a : Ok live U) (b : Ok live H) :
    Ok live (fun d => prep (l d) (U d) (H d)) := by
  have t := Ok.one live Single
  exact ((t.kron a.adj).mul (((pos_cost k).mul b).mul (neg_cost k).adj)).mul (t.kron a)

theorem slc_cost (u : Ok live H) (j : B) : Ok live (fun d => slc (H d) j) :=
  u.submatrix (fun i => (i,j)) (fun i => (i,j))

theorem finish_cost {L : Samples → Single} (k : Ok live l) (c : Ok live L)
    (a : Ok live U) (b : Ok live V) :
    Ok live (fun d => finish (l d) (L d) (U d) (V d)) := by
  have w := detPhase_cost a
  have r := remove_cost w a
  have s := remove_cost w.flipC b
  have z := tracePhase_cost (r.sub s)
  have p := info_cost k
  have m : Ok live (fun d => (finish (l d) (L d) (U d) (V d)).layer) :=
    layer_cost p.fst p.snd.fst z p.snd.snd.snd.fst p.snd.snd.snd.snd
  change Ok live (fun d => (finish (l d) (L d) (U d) (V d)).fields)
  exact m.pair (c.pair (w.pair ((sandwich_cost z r).pair (sandwich_cost z s))))

theorem balance_cost (h : Ok live H) (a : Ok live U) (b : Ok live V)
    (g : ∀ d, U d ∈ SU B) : Ok live (fun d => balance (H d) (U d) (V d) (g d)) := by
  have k := firstLayer_cost h a b g
  have c := direction_cost (common_cost b (gram_cost h a 0) (gram_cost h a 1))
  have m := prep_cost k c h
  exact finish_cost k c (slc_cost m 0) (slc_cost m 1)

def lastInput (d : Samples) := pairGate (Q3 d)
def relative (d : Samples) := (newQ2 d)ᴴ * lastInput d
def initial (d : Samples) :=
  balance (relative d) (InputCubic.frameA d) (InputCubic.frameR d) (InputCubic.aligned_input d).1

theorem lastInput_ok (d : Samples) : lastInput d ∈ SU P := (Q3_ok d).1
theorem initial_ok (d : Samples) : Balanced (relative d) (initial d) :=
  balance_ok (Sectors.su_mul (adj (newQ2_unit d)) (lastInput_ok d)) (InputCubic.aligned_input d)

theorem lastInput_cost : Ok live lastInput := pair_cost Q3_cost
theorem relative_cost : Ok live relative := newQ2_cost.adj.mul lastInput_cost
theorem initial_cost : Ok live initial :=
  balance_cost relative_cost InputCubic.frameA_cost InputCubic.frameR_cost
    (fun d => (InputCubic.aligned_input d).1)

end SU8.GateRun
