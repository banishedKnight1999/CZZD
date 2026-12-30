import SU8.EmitLast

/-! Check all slots, including the padding used before the two
middle layers have been inserted. -/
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
open SU8.FinalSectors

theorem leftX_cost : Ok live leftX :=
  extract_cost computedTail_cost.X₀ (fun d => (computedTail_ok d).X₀)
theorem leftY_cost : Ok live leftY :=
  extract_cost computedTail_cost.X₁ (fun d => (computedTail_ok d).X₁)

theorem leftTable_cost {p : Samples → Circle} (b : Ok live p) :
    Computed (fun d => leftTable d (p d)) := by
  have h := computedTail_cost
  have o := Ok.oneC live
  have f := extract_cost h.F (fun d => (computedTail_ok d).F)
  have u := extract_cost h.U (fun d => (computedTail_ok d).U)
  have v := extract_cost h.V (fun d => (computedTail_ok d).V)
  have w := extract_cost h.W (fun d => (computedTail_ok d).W)
  have z : Ok live (fun _ => imaginary) := Ok.subtype (Ok.I live)
  refine ⟨o.rotY,o.rotY,f,u,?_,Ok.array (fun _ => o.rotY),finalY_cost,
    (b.timesC z.flipC).timesC h.u,h.k,h.h,?_,?_,?_⟩
  · apply Ok.array
    intro i
    fin_cases i
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    · exact w
    exact v
  · apply Ok.array
    intro i
    fin_cases i
    · exact o
    · exact o
    · exact o
    · exact o
    · exact o
    exact h.w
  · apply Ok.array
    intro i
    fin_cases i
    · exact o
    · exact o
    · exact o
    · exact o
    · exact h.d
    · exact h.b
    exact h.v
  apply Ok.array
  intro i
  fin_cases i
  · exact o
  · exact o
  · exact o
  · exact o
  · exact o
  · exact h.f
  · exact h.c
  exact h.a

end SU8.Emission
