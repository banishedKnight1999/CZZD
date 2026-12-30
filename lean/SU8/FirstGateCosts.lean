import SU8.FirstGate

/-! The first layer, its conjugating basis and the common
Gram matrix are computed before any subsequent phase adjustment. -/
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
variable {H : Samples → Pair} {A X Y r : Samples → Single}

theorem gram_cost (h : Ok live H) (a : Ok live A) (j : B) :
    Ok live (fun d => gram (H d) (A d) j) := by
  have t := Ok.one live Single
  have q := block_cost (((a.adj.kron t).mul h).mul (a.kron t)) j j
  exact q.adj.mul q

theorem scaled_cost (a : Ok live A) (b : Ok live r) (x : Ok live X) :
    Ok live (fun d => scaled (A d) (r d) (X d)) :=
  (halfTurn_cost b).rotZ.cov (a.cov x)

theorem coupling_cost (a : Ok live r) (b : Ok live X) (c : Ok live Y) :
    Ok live (fun d => coupling (r d) (X d) (Y d)) := by
  have t := axes_cost a (b.sub c)
  exact alignPhase_cost ((scaled_cost t a b).cell 0 1) ((scaled_cost t a c).cell 0 1)

theorem common_cost (a : Ok live r) (b : Ok live X) (c : Ok live Y) :
    Ok live (fun d => common (r d) (X d) (Y d)) :=
  (coupling_cost a b c).rotZ.adj.cov (scaled_cost (axes_cost a (b.sub c)) a b)

theorem firstLayer_cost (h : Ok live H) (a : Ok live A) (b : Ok live r)
    (k : ∀ d, A d ∈ SU B) :
    Ok live (fun d => firstLayer (H d) (A d) (r d) (k d)) := by
  have x := gram_cost h a 0
  have y := gram_cost h a 1
  exact layer_cost a.adj (axes_cost b (x.sub y)).adj (Ok.oneC live) (halfTurn_cost b)
    (coupling_cost b x y)

end SU8.GateRun
