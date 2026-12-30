import SU8.MatrixMinors
import SU8.Reconstruct

/-! Coordinates of phases and single-qubit gates.
The unit-norm constraints are polynomial tests. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open SU8.Word SU8.Reconstruct
open scoped ComplexConjugate
variable {D : Type} {F : Domain D} {z w : D → Circle} {a b : D → Full}

instance circleSolvable : Solvable Circle :=
  Solvable.subtype oneC (fun G => Ok.one G ℂ) fun _ _ _ h => h.unit

def idleFull : Full := ⟨(1,0),by simp⟩
def idleRed : Reduced := ⟨(1,0),by simp⟩

theorem Ok.idleFull (F : Domain D) : Ok F (fun _ => SignTable.idleFull) :=
  Ok.subtype ((Ok.one F ℂ).pair (Ok.zero F ℂ))

instance fullSolvable : Solvable Full :=
  Solvable.subtype idleFull (fun G => (Ok.idleFull G).val)
    fun _ _ _ h => (h.fst.ns.add h.snd.ns).eq (Reg.one _)

instance redSolvable : Solvable Reduced :=
  Solvable.subtype idleRed (fun G => (Ok.one G ℝ).pair (Ok.zero G ℂ))
    fun _ _ _ h => ((h.fst.real.pow 2).add h.snd.ns).eq (Reg.one _)

theorem Ok.oneC (F : Domain D) : Ok F (fun _ => Reconstruct.oneC) :=
  Ok.subtype (Ok.one F ℂ)

theorem Ok.flipC (hz : Ok F z) : Ok F (fun d => Reconstruct.flip (z d)) := Ok.subtype hz.val.conj

theorem Ok.timesC (hz : Ok F z) (hw : Ok F w) : Ok F (fun d => Reconstruct.times (z d) (w d)) :=
  Ok.subtype (hz.val.mul hw.val)

theorem Ok.rotY (hz : Ok F z) : Ok F (fun d => Reconstruct.rotY (z d)) :=
  Ok.subtype (hz.val.re.cx.pair hz.val.im.cx)

theorem Ok.rotZ (hz : Ok F z) : Ok F (fun d => Reconstruct.rotZ (z d)) := by
  apply Ok.diag
  apply Ok.array
  intro i
  by_cases hi : i = 0
  · simpa only [pick,if_pos hi] using hz.val
  simpa only [pick,if_neg hi,Complex.star_def] using hz.val.conj

theorem Ok.advance (ha : Ok F a) (hz : Ok F z) :
    Ok F (fun d => Reconstruct.advance (a d) (z d)) :=
  Ok.subtype ((ha.val.fst.mul hz.val).pair (ha.val.snd.mul hz.val.conj))

theorem Ok.full {r : D → Reduced} (h : Ok F r) : Ok F (fun d => Reconstruct.full (r d)) :=
  Ok.subtype (h.val.fst.real.cx.pair h.val.snd)

theorem Ok.spin {u v : D → ℂ} (hu : Ok F u) (hv : Ok F v) :
    Ok F (fun d => Word.spin (u d) (v d)) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact hu
  · exact hv
  · exact hv.conj.neg
  exact hu.conj

theorem Ok.frame (ha : Ok F a) : Ok F (fun d => Reconstruct.frame (a d)) :=
  ha.val.fst.spin ha.val.snd

end SU8.SignTable
