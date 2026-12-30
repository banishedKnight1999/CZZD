import SU8.PlaneTransport

/-! Cost of both transported vectors, the normal and the
correlation axis, including the rotations of the local factors. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.BellOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.CompiledCartan SU8.RightPlane SU8.LeftBorder SU8.Marker
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
variable {p q t : D₀ → ℂ}

theorem xy_cost (h : Ok F t) : Ok F (fun d => xy (t d)) := by
  apply Ok.matrix;intro i j
  fin_cases i <;> fin_cases j
  · exact Ok.zero F ℂ
  · exact h
  · exact h.conj
  exact Ok.zero F ℂ

theorem firstXY_cost (a : Ok F p) (b : Ok F q) (c : Ok F t) :
    Ok F (fun d => firstXY (p d) (q d) (t d)) :=
  ((a.re.cx.mul b.re.cx).mul c).add ((a.im.cx.mul b.im.cx).mul c.conj)

theorem secondXY_cost (a : Ok F p) (b : Ok F q) (c : Ok F t) :
    Ok F (fun d => secondXY (p d) (q d) (t d)) :=
  (Ok.I F).mul (((a.im.cx.mul b.re.cx).mul c.conj).sub ((a.re.cx.mul b.im.cx).mul c))

variable {W : Samples → Pair} {x : Samples → Single}

theorem normal_cost (a : Ok live W) (h : ∀ d, W d ∈ SU P) :
    Ok live (fun d => normal (W d) (h d)) :=
  (data_cost (liftPair_cost a.adj (fun d => adj (h d)))).fst.adj.cov (Ok.pauliZ live)

theorem corr_cost (a : Ok live W) (h : ∀ d, W d ∈ SU P) :
    Ok live (fun d => corr (W d) (h d)) :=
  (data_cost (liftPair_cost a.adj (fun d => adj (h d)))).snd.snd.fst.cov (Ok.pauliZ live)

theorem vectorAt_cost (a : Ok live W) (h : ∀ d, W d ∈ SU P) (b : Ok live x) :
    Ok live (fun d => vectorAt (W d) (h d) (x d)) := by
  have v := data_cost (liftPair_cost a.adj (fun d => adj (h d)))
  have g := realChart_cost a.adj (fun d => adj (h d))
  exact v.snd.snd.fst.cov (xy_cost (firstXY_cost (value_cost_of g 1) (value_cost_of g 0)
    ((v.fst.cov b).cell 0 1)))

theorem otherAt_cost (a : Ok live W) (h : ∀ d, W d ∈ SU P) (b : Ok live x) :
    Ok live (fun d => otherAt (W d) (h d) (x d)) := by
  have v := data_cost (liftPair_cost a.adj (fun d => adj (h d)))
  have g := realChart_cost a.adj (fun d => adj (h d))
  exact v.snd.snd.snd.fst.cov (xy_cost (secondXY_cost (value_cost_of g 1) (value_cost_of g 0)
    ((v.fst.cov b).cell 0 1)))

end SU8.BellOrder
