import SU8.PauliAxis

/-! All Pauli coordinates, branch tests and the selected frame
are computable on the live input. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
variable {x y : V 3} {H U : Single}
variable {D : Type} {F : Domain D} {a : D → V 3} {u : D → Single}

theorem vec_cost (h : Ok F u) : Ok F (fun d => vec (u d)) := by
  apply Ok.array; intro i; fin_cases i
  · exact (h.cell 0 1).re.ok
  · exact (h.cell 0 1).im.neg.ok
  exact (h.cell 0 0).re.ok

theorem spinVec_cost (h : Ok F u) : Ok F (fun d => spinVec (u d)) := by
  apply Ok.array; intro i; fin_cases i
  · exact (h.cell 0 1).im.ok
  · exact (h.cell 0 1).re.ok
  exact (h.cell 0 0).im.ok

theorem mat_cost (h : Ok F a) : Ok F (fun d => mat (a d)) := by
  have r := (h.entry 0).real.cx
  have s := (h.entry 1).real.cx.mul (Ok.I F)
  have t := (h.entry 2).real.cx
  apply Ok.matrix
  intro i j;fin_cases i <;> fin_cases j
  · exact t
  · exact r.sub s
  · exact r.add s
  exact t.neg

variable {v : Samples → V 3} {W T : Samples → Single}

theorem len_cost (a : Ok live v) : Reg live (fun d => len (v d)) :=
  live_sqrt (RealBasis.dot_cost a a)

theorem normalized_cost (a : Ok live v) : Ok live (fun d => normalized (v d)) :=
  Ok.array fun i => ((len_cost a).inv.mul (a.entry i).real).ok

theorem zero_cost (F : Domain D) : Ok F (fun _ => (0:V 3)) :=
  Ok.array fun _ => Ok.zero F ℝ

theorem along_cost (a : Ok live W) (b : Ok live T) :
    Ok live (fun d => along (W d) (T d)) :=
  mat_cost (Ok.branch ((spinVec_cost a).eq (zero_cost live))
    (QuaternionLift.tangent_cost (vec_cost b)) (normalized_cost (spinVec_cost a)))

theorem phase_cost (a : Ok live W) : Ok live (fun d => phase (W d)) :=
  ((a.cell 0 0).re.cx.add ((len_cost (spinVec_cost a)).cx.mul (Ok.I live))).argument

theorem axes_cost (a : Ok live W) (b : Ok live T) : Ok live (fun d => axes (W d) (T d)) :=
  free_cost (along_cost a b)

end SU8.PauliVector
