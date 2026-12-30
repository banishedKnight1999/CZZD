import SU8.BoundaryEquation
import SU8.InteractionParts

/-! Fixed-size matrix arithmetic computes the Pauli coefficients
and the two linear forms, with no angle search. -/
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
variable {A D : D₀ → Pair} {r s : D₀ → V 3}

theorem realPart_cost (a : Ok F A) : Ok F (fun d => realPart (A d)) :=
  (a.add a.adj).scale (Ok.int F ℂ 2).cinv

theorem imagPart_cost (a : Ok F A) : Ok F (fun d => imagPart (A d)) :=
  (a.sub a.adj).scale ((Ok.I F).mul (Ok.int F ℂ 2)).cinv

theorem scalar_cost (a : Ok F A) : Reg F (fun d => scalar (A d)) :=
  a.trace.im.div (Reg.nat F 4)

theorem imaginary_cost (a : Ok F A) : Ok F (fun d => imaginary (A d)) :=
  (imagPart_cost a).sub ((Ok.one F Pair).scale (scalar_cost a).cx)

theorem jordan_cost (a : Ok F A) (b : Ok F D) : Ok F (fun d => jordan (A d) (D d)) :=
  (a.mul b).add (b.mul a)

theorem coeff_cost (a : Ok F A) (b : Ok F D) (f : Ok F r) (g : Ok F s) :
    Reg F (fun d => coeff (A d) (D d) (r d) (s d)) :=
  ((jordan_cost (tensor_cost g f) a).mul b).trace.re.div (Reg.nat F 8)

theorem gradient_cost (a : Ok F A) (b : Ok F D) (f : Ok F r) :
    Ok F (fun d => gradient (coeff (A d) (D d) (r d))) :=
  Ok.array fun i => (coeff_cost a b f (axis_cost F i)).ok

end SU8.OutputBoundary
