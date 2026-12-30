import SU8.BoundarySlots
import SU8.BothTriples

/-! The spectator frames and both 23 couplings are now fixed.
Only the two controlled Euler decompositions remain to be inserted. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
variable {l r : Samples → Native} {x y u v : Samples → Full} {a b : Samples → Circle}

theorem stitch_cost (L : Computed l) (R : Computed r)
    (f : Ok live x) (g : Ok live y) (s : Ok live u) (t : Ok live v)
    (m : Ok live a) (n : Ok live b) :
    Computed (fun d => stitch (l d) (r d) (x d) (y d) (u d) (v d) (a d) (b d)) := by
  have o := Ok.oneC live
  refine ⟨R.in1,g,L.out2,L.out3,?_,?_,L.outY,L.outZ,L.y6,L.y7,?_,?_,?_⟩
  · apply Ok.array
    intro i
    fin_cases i
    · exact R.v2.entry 0
    · exact R.v2.entry 1
    · exact R.v2.entry 2
    · exact s
    · exact o.rotY
    · exact f
    · exact L.v2.entry 6
    exact L.v2.entry 7
  · apply Ok.array
    intro i
    fin_cases i
    · exact R.v3.entry 0
    · exact R.v3.entry 1
    · exact R.v3.entry 2
    · exact t
    exact o.rotY
  · apply Ok.array
    intro i
    fin_cases i
    · exact R.p12.entry 0
    · exact R.p12.entry 1
    · exact R.p12.entry 2
    · exact o
    · exact o
    exact L.p12.entry 5
  · apply Ok.array
    intro i
    fin_cases i
    · exact R.p13.entry 0
    · exact R.p13.entry 1
    · exact o
    · exact o
    · exact L.p13.entry 4
    · exact L.p13.entry 5
    exact L.p13.entry 6
  apply Ok.array
  intro i
  fin_cases i
  · exact R.p23.entry 0
  · exact R.p23.entry 1
  · exact R.p23.entry 2
  · exact n
  · exact m
  · exact L.p23.entry 5
  · exact L.p23.entry 6
  exact L.p23.entry 7

open SU8.OutputBoundary (xiL_cost rL_cost tL_cost zL_cost)
open SU8.AdjustInput (etaR_cost tR_cost)
open SU8.ThirdLayer (rR_cost zR_cost)

theorem stitched_cost : Computed (fun d => stitched (ends d)) :=
  stitch_cost beforeCenter_cost rightTable_cost
    (post_cost leftX_cost xiL_cost rL_cost) (post_cost leftY_cost etaR_cost tL_cost)
    (pre_cost rightX_cost xiL_cost rR_cost) (pre_cost rightY_cost etaR_cost tR_cost)
    zL_cost zR_cost

end SU8.Emission
