import SU8.EmitFirst

/-! The first table consumes three layers of the input
compiler. The 13 angle of the third step remains identically zero. -/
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
open SU8.RightLayers (Layer)
variable {l m n : Samples → Layer} {v : Samples → Full}

theorem fillRight_cost (a : Ok live l) (b : Ok live m) (c : Ok live n) (h : Ok live v) :
    Computed (fun d => fillRight (l d) (m d) (n d) (v d)) := by
  have o := Ok.oneC live
  have f := GateRun.info_cost a
  have g := GateRun.info_cost b
  have k := GateRun.info_cost c
  have x := f.snd.snd
  have y := g.snd.snd
  have z := k.snd.snd
  refine ⟨h,o.rotY,o.rotY,o.rotY,?_,?_,o,o,o,o,?_,?_,?_⟩
  · apply Ok.array
    intro i
    fin_cases i
    · exact extract_cost f.fst (fun d => (l d).ha)
    · exact extract_cost g.fst (fun d => (m d).ha)
    · exact extract_cost k.fst (fun d => (n d).ha)
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    · exact o.rotY
    exact o.rotY
  · apply Ok.array
    intro i
    fin_cases i
    · exact extract_cost f.snd.fst (fun d => (l d).hb)
    · exact extract_cost g.snd.fst (fun d => (m d).hb)
    · exact extract_cost k.snd.fst (fun d => (n d).hb)
    · exact o.rotY
    exact o.rotY
  · apply Ok.array
    intro i
    fin_cases i
    · exact x.fst
    · exact y.fst
    · exact z.fst
    · exact o
    · exact o
    exact o
  · apply Ok.array
    intro i
    fin_cases i
    · exact x.snd.fst
    · exact y.snd.fst
    · exact o
    · exact o
    · exact o
    · exact o
    exact o
  apply Ok.array
  intro i
  fin_cases i
  · exact x.snd.snd
  · exact y.snd.snd
  · exact z.snd.snd
  · exact o
  · exact o
  · exact o
  · exact o
  exact o

theorem firstFrame_cost {p : Samples → Circle} (b : Ok live p) (h : Ok live v) :
    Ok live (fun d => firstFrame (p d) (v d)) :=
  extract_cost ((quarter_cost.flipC.rotZ.mul b.rotZ).mul h.frame)
    (fun d => su_mul (su_mul (su_z _) (su_z _)) (su_frame (v d)))

end SU8.Emission
