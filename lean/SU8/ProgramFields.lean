import SU8.EncloseSectors
import SU8.SixthCosts
import SU8.LeftEmit

/-! Record the cost of every entry of the native and reduced
programs. For a special unitary, its first row supplies the stored frame. -/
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
structure Computed {A : Type} [Coordinates A] (g : Samples → Shape A) : Prop where
  in1 : Ok live (fun d => (g d).in1)
  mid3 : Ok live (fun d => (g d).mid3)
  out2 : Ok live (fun d => (g d).out2)
  out3 : Ok live (fun d => (g d).out3)
  v2 : Ok live (fun d => (g d).v2)
  v3 : Ok live (fun d => (g d).v3)
  outY : Ok live (fun d => (g d).outY)
  outZ : Ok live (fun d => (g d).outZ)
  y6 : Ok live (fun d => (g d).y6)
  y7 : Ok live (fun d => (g d).y7)
  p12 : Ok live (fun d => (g d).p12)
  p13 : Ok live (fun d => (g d).p13)
  p23 : Ok live (fun d => (g d).p23)

def extract (U : Single) (h : U ∈ SU B) : Reconstruct.Full :=
  ⟨(U 0 0,U 0 1),by
    have e := un_of_su h
    rw [Sectors.spin_form h] at e
    simpa only [Complex.sq_norm] using row_norm e⟩

theorem extract_frame {U : Single} (h : U ∈ SU B) : frame (extract U h) = U :=
  (Sectors.spin_form h).symm

theorem extract_cost {U : Samples → Single} (b : Ok live U) (h : ∀ d, U d ∈ SU B) :
    Ok live (fun d => extract (U d) (h d)) :=
  Ok.subtype ((b.cell 0 0).pair (b.cell 0 1))

open SU8.FinalSectors SU8.OutputSplit

theorem computedTail_cost : Tail.Computed computedTail := by
  have t := tail_cost block_cost deltaL_cost
  exact ⟨C₀_cost.mul t.F,C₁_cost.mul t.U,t.V,t.W,t.X₀.mul D₀_cost,t.X₁.mul D₁_cost,
    t.u,t.v,t.w,t.a,t.b,t.c,t.d,t.h,t.k,t.f⟩

end SU8.Emission
