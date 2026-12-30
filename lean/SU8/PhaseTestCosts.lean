import SU8.MatchedAxis
import SU8.BalanceCosts
import SU8.RightSpin

/-! Evaluate the two coefficients of the spin-transpose test.
The selected phase is part of the actual second-layer construction. -/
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
variable {U V : D₀ → Single} {T : D₀ → Pair} {z : D₀ → Circle}

theorem pzero_cost (F : Domain D₀) : Ok F (fun _ => pzero) := by
  apply Ok.matrix;intro i j
  fin_cases i <;> fin_cases j <;> first | exact Ok.one F ℂ | exact Ok.zero F ℂ

theorem pone_cost (F : Domain D₀) : Ok F (fun _ => pone) := by
  apply Ok.matrix;intro i j
  fin_cases i <;> fin_cases j <;> first | exact Ok.one F ℂ | exact Ok.zero F ℂ

theorem pauliY_cost (F : Domain D₀) : Ok F (fun _ => pauliY) := by
  apply Ok.matrix;intro i j
  fin_cases i <;> fin_cases j
  · exact Ok.zero F ℂ
  · exact (Ok.I F).neg
  · exact Ok.I F
  exact Ok.zero F ℂ

theorem dual_cost (h : Ok F T) : Ok F (fun d => dual (T d)) := by
  have j := (pauliY_cost F).kron (pauliY_cost F)
  exact (j.mul h.transpose).mul j

theorem sectors_cost (a : Ok F U) (b : Ok F V) : Ok F (fun d => RightLayers.sectors (U d) (V d)) :=
  (a.kron (pzero_cost F)).add (b.kron (pone_cost F))

theorem test_cost (a : Ok F T) (b : Ok F U) : Reg F (fun d => test (T d) (U d)) :=
  ((sectors_cost b b.adj).mul a).trace.im

theorem conjugate_cost (a : Ok F U) (b : Ok F V) (e : Ok F z) :
    Ok F (fun d => conjQ (U d) (V d) (z d)) := (b.mul e.rotZ).mul a.adj

theorem outer_cost {l : D₀ → Layer} (k : Ok F l) (b : Ok F U) (c : Ok F T) :
    Ok F (fun d => outer (l d) (U d) (T d)) :=
  ((Ok.one F Single).kron b.adj).mul ((neg_cost k).mul c.adj)

theorem intertwiner_cost {A B : Samples → Single} {X : Samples → Pair}
    (a : Ok live A) (b : Ok live B) (h : Ok live X) :
    Ok live (fun d => intertwiner (A d) (B d) (X d)) := by
  have s := spinBasis_cost a
  have t := spinBasis_cost b
  exact conjugate_cost s t (linear_cost (test_cost h (conjugate_cost s t (Ok.oneC live)))
    (test_cost h (conjugate_cost s t (Ok.subtype (Ok.I live)))))

end SU8.GateRun
