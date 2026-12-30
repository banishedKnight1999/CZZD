import SU8.MarkerPlanes
import SU8.MarkerTests

/-! Each of the sixteen possible supports has an explicit
coordinate formula. All decisions precede normalization and rounding. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
variable {a : Samples → Rv} {b c e : Samples → Circle}

theorem trial_cost (v : Ok live a) (i : Fin 16) :
    Ok live (fun j => trial (a j) i) := by
  have p := Reg.zero live
  have q := Reg.one live
  fin_cases i
  · exact (QuaternionLift.quat_cost q p p p).pair (QuaternionLift.quat_cost q p p p)
  · exact (QuaternionLift.quat_cost p q p p).pair (QuaternionLift.quat_cost p q p p)
  · exact (QuaternionLift.quat_cost p p q p).pair (QuaternionLift.quat_cost p p q p)
  · exact (QuaternionLift.quat_cost p p p q).pair (QuaternionLift.quat_cost p p p q)
  · have t := linear_cost (v.entry 2).real (v.entry 1).real
    exact (QuaternionLift.quat_cost t.val.re p p t.val.im).pair (QuaternionLift.quat_cost t.val.re p p t.val.im)
  · have t := linear_cost (v.entry 3).real.neg (v.entry 0).real
    exact (QuaternionLift.quat_cost p t.val.re t.val.im p).pair (QuaternionLift.quat_cost p t.val.re t.val.im p)
  · have t := linear_cost (v.entry 2).real (v.entry 1).real
    exact (QuaternionLift.quat_cost t.val.re p p t.val.im.neg).pair (QuaternionLift.quat_cost t.val.re p p t.val.im)
  · have t := linear_cost (v.entry 3).real.neg (v.entry 0).real
    exact (QuaternionLift.quat_cost p t.val.re t.val.im.neg p).pair (QuaternionLift.quat_cost p t.val.re t.val.im p)
  · have t := linear_cost (v.entry 3).real.neg (v.entry 1).real
    exact (QuaternionLift.quat_cost p t.val.re p t.val.im).pair (QuaternionLift.quat_cost p t.val.re p t.val.im)
  · have t := linear_cost (v.entry 2).real (v.entry 0).real
    exact (QuaternionLift.quat_cost t.val.re p t.val.im p).pair (QuaternionLift.quat_cost t.val.re p t.val.im p)
  · have t := linear_cost (v.entry 3).real.neg (v.entry 1).real
    exact (QuaternionLift.quat_cost p t.val.re p t.val.im.neg).pair (QuaternionLift.quat_cost p t.val.re p t.val.im)
  · have t := linear_cost (v.entry 2).real (v.entry 0).real
    exact (QuaternionLift.quat_cost t.val.re p t.val.im.neg p).pair (QuaternionLift.quat_cost t.val.re p t.val.im p)
  · have t := linear_cost (v.entry 2).real (v.entry 3).real.neg
    exact (QuaternionLift.quat_cost t.val.re t.val.im p p).pair (QuaternionLift.quat_cost t.val.re t.val.im p p)
  · have t := linear_cost (v.entry 0).real (v.entry 1).real
    exact (QuaternionLift.quat_cost p p t.val.re t.val.im).pair (QuaternionLift.quat_cost p p t.val.re t.val.im)
  · have t := linear_cost (v.entry 2).real (v.entry 3).real.neg
    exact (QuaternionLift.quat_cost t.val.re t.val.im.neg p p).pair (QuaternionLift.quat_cost t.val.re t.val.im p p)
  · have t := linear_cost (v.entry 0).real (v.entry 1).real
    exact (QuaternionLift.quat_cost p p t.val.re t.val.im.neg).pair (QuaternionLift.quat_cost p p t.val.re t.val.im)

theorem selected_cost (r : Ok live a) (u : Ok live b) (v : Ok live c) (w : Ok live e)
    (h : ∀ j, Cases (a j) (b j) (c j) (e j)) :
    Ok live (fun j => selected (a j) (b j) (c j) (e j) (h j)) :=
  Ok.select (y:=fun i j => trial (a j) i) (select_test r u v w h) (trial_cost r)

end SU8.SharedGate
