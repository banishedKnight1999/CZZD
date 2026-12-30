import SU8.FrameCosts
import SU8.RightBlock

/-! The two branches of one layer share the same local gates
and the same spectator coupling. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable

open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
def layerInfo (l : Layer) := (l.a,l.b,l.x,l.y,l.z)

instance layerCoordinates : Coordinates Layer where
  check F x := Ok F (fun d => layerInfo (x d))
  substitute t h := h.pull t

variable {l : D₀ → Layer} {w : D₀ → Circle} {H : D₀ → Pair}

theorem info_cost (b : Ok F l) : Ok F (fun d => layerInfo (l d)) := b

theorem layer_cost (a : Ok F (fun d => (l d).a)) (b : Ok F (fun d => (l d).b))
    (x : Ok F (fun d => (l d).x)) (y : Ok F (fun d => (l d).y))
    (z : Ok F (fun d => (l d).z)) : Ok F l :=
  show Ok F (fun d => layerInfo (l d)) from a.pair (b.pair (x.pair (y.pair z)))

theorem zz_cost (h : Ok F w) : Ok F (fun d => zz2 (w d)) := by
  apply Ok.diag
  apply Ok.array
  intro i
  by_cases t : i.1 = i.2
  · simpa only [if_pos t] using h.val
  simpa only [if_neg t] using h.val.conj

theorem pos_cost (a : Ok F l) : Ok F (fun d => (l d).pos) := by
  have b := info_cost a
  have g := b.snd.snd
  exact ((g.fst.rotZ.kron g.snd.fst.rotZ).mul (zz_cost g.snd.snd)).mul (b.fst.kron b.snd.fst)

theorem neg_cost (a : Ok F l) : Ok F (fun d => (l d).neg) := by
  have b := info_cost a
  have g := b.snd.snd
  exact ((g.fst.flipC.rotZ.kron g.snd.fst.flipC.rotZ).mul (zz_cost g.snd.snd)).mul
    (b.fst.kron b.snd.fst)

theorem block_cost (h : Ok F H) (i j : B) :
    Ok F (fun d => RightLayers.blk (H d) i j) := h.submatrix (Prod.mk i) (Prod.mk j)

end SU8.GateRun
