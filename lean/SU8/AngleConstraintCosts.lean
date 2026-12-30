import SU8.BoundaryAngles
import SU8.InteractionCosts
import SU8.OutputLatitude

/-! Select the first axis and its rotation by the same formulas
in the gate circuit and the sign tests. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
variable {A D : Samples → Pair} {r : Samples → ℝ} {s : Samples → V 3}

theorem constraint_cost (a : Ok live A) (b : Ok live D) (c : Reg live r) (h : Ok live s) :
    Ok live (fun d => constraint (A d) (D d) (r d) (s d)) :=
  Ok.array fun i =>
    ((strength_cost b).ok.mul ((gradient_cost a (Ok.one live Pair) h).entry i)).sub
      (c.ok.mul ((gradient_cost a (joint_cost b) h).entry i))

theorem primary_cost (a : Ok live A) (b : Ok live D) (c : Reg live r) (h : Ok live s) :
    Ok live (fun d => primary (A d) (D d) (r d) (s d)) :=
  Ok.branch (b.eq (Ok.zero live Pair)) (rowDir_cost a)
    (normal_cost (rowDir_cost b) (constraint_cost a b c h))

theorem lambda_cost (a : Ok live A) (b : Ok live D) (c : Reg live r) (h : Ok live s) :
    Ok live (fun d => lambda (A d) (D d) (r d) (s d)) := by
  have p := primary_cost a b c h
  exact Ok.branch (b.eq (Ok.zero live Pair))
    (GateRun.double_cost c (coeff_cost a (Ok.one live Pair) h p).neg)
    (GateRun.double_cost (strength_cost b) (coeff_cost a (joint_cost b) h p).neg)

end SU8.OutputBoundary
