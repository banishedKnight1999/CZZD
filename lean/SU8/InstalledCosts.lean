import SU8.InstallCenter
import SU8.EulerCosts
import SU8.BoundarySlotCosts

/-! Algebraic coordinates for all eight steps, including the
controlled middle rotations and the diagonal phase compensation. -/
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
variable {g : Samples → Native} {u k v x w y : Samples → Circle}

theorem install_cost (a : Computed g) (hu : Ok live u) (hk : Ok live k) (hv : Ok live v)
    (hx : Ok live x) (hw : Ok live w) (hy : Ok live y) :
    Computed (fun d => install (g d) (u d) (k d) (v d) (x d) (w d) (y d)) := by
  refine ⟨a.in1,a.mid3,a.out2,a.out3,?_,?_,a.outY,a.outZ,a.y6,a.y7,?_,?_,a.p23⟩
  · exact Ok.array fun i => Ok.branch (Test.const live (i=4)) hk.rotY (a.v2.entry i)
  · exact Ok.array fun i => Ok.branch (Test.const live (i=4)) hw.rotY (a.v3.entry i)
  · exact Ok.array fun i => Ok.branch (Test.const live (i=3)) hv
      (Ok.branch (Test.const live (i=4)) hu (a.p12.entry i))
  exact Ok.array fun i => Ok.branch (Test.const live (i=2)) hy
    (Ok.branch (Test.const live (i=3)) hx (a.p13.entry i))

variable {n : ℕ} {f : Samples → Fin n → Full}

theorem feed_cost (h : Ok live f) (i : ℕ) :
    Ok live (fun d => feed (f d) i) := by
  induction i with
  | zero => exact Ok.oneC live
  | succ i ih =>
    by_cases e : i < n
    · simpa only [feed,dif_pos e] using ((h.entry ⟨i,e⟩).advance ih).val.fst.argument
    simpa only [feed,dif_neg e] using Ok.oneC live

theorem reduced_cost (h : Ok live f) :
    Ok live (fun d => Reconstruct.reduced (f d)) := by
  apply Ok.array
  intro i
  have r := ((h.entry i).advance (feed_cost h i.val)).val
  exact Ok.subtype (r.fst.modulus.ok.pair (r.fst.argument.val.conj.mul r.snd))

theorem normalize_cost (a : Computed g) :
    Computed (fun d => Reconstruct.normalize (g d)) :=
  ⟨a.in1,a.mid3.advance (feed_cost a.v3 5),a.out2.advance (feed_cost a.v2 8),a.out3,
    reduced_cost a.v2,reduced_cost a.v3,a.outY,a.outZ.timesC quarter_cost,a.y6,a.y7,
    a.p12,a.p13,a.p23⟩

end SU8.Emission
