import SU8.PlaneCoordinates
import SU8.BellOrderCosts

/-! Restore the local gates on both sides of the two-axis
Cartan factor with the quaternion lifting procedure. -/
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
open SU8.QuaternionLift

variable {K : Pair}
def liftPair (K : Pair) (s : K ∈ SU P) :=
  let c := realChart K s
  let h := real_correct s
  assemble _ _ (lift_rotation h.left) (lift_rotation h.right) ![c.x,c.y,c.z]

theorem lifted_unit (s : K ∈ SU P) : (liftPair K s).unit := by
  have a := lift_rotation (real_correct s).left
  have b := lift_rotation (real_correct s).right
  exact ⟨first_su a,second_su a,first_su b,second_su b⟩

theorem lifted_eq (s : K ∈ SU P) (t : (trace (K * RightLayers.dual K)).im = 0) :
    let c := realChart K s
    let u := liftPair K s
    K = c.z.val • ((u.la ⊗ₖ u.lb) * coreXY (value c 1) (value c 0) * (u.pa ⊗ₖ u.pb)) := by
  have h := real_correct s
  have e := parity_form h (real_last s t)
  rw [QuaternionLift.restore (lift_rotation h.left),QuaternionLift.restore (lift_rotation h.right)] at e
  exact e

variable {Y : Samples → Pair}

theorem realChart_cost (v : Ok live Y) (s : ∀ d, Y d ∈ SU P) :
    Ok live (fun d => realChart (Y d) (s d)) :=
  choose_cost (raw_cost (toBell_cost v) (fun d => bell_special (s d))) doubleSine
    (fun x => (x.val.pow 2).im)

theorem value_cost_of {a : D₀ → Chart} (h : Ok F a) (i : Fin 4) :
    Ok F (fun d => value (a d) i) :=
  (fields_cost h).snd.snd.snd.snd.val.conj.mul ((signs_cost h).entry i)

theorem liftPair_cost (v : Ok live Y) (s : ∀ d, Y d ∈ SU P) :
    Ok live (fun d => liftPair (Y d) (s d)) := by
  have w := fields_cost (realChart_cost v s)
  let q' := fun d => realChart (Y d) (s d)
  have q := w.snd.snd
  have a : Ok live (fun d => (![ (q' d).x,(q' d).y,(q' d).z] : CompiledCartan.Triple)) := by
    apply Ok.array; intro i; fin_cases i
    · exact q.fst
    · exact q.snd.fst
    exact q.snd.snd
  exact assemble_cost (toPair_cost w.fst) (toPair_cost w.snd.fst) a
    (fun d => lift_rotation (real_correct (s d)).left)
    (fun d => lift_rotation (real_correct (s d)).right)

end SU8.BellOrder
