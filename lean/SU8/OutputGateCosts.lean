import SU8.OutputGate
import SU8.AngleConstraintCosts

/-! Circuit bounds from the shared output matrix and the
prescribed meridian to the conjugated pair. -/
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
variable {A : Samples → Pair} {e : Samples → Circle}

theorem mAxis_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => mAxis (A d) (e d)) :=
  second_cost (imaginary_cost a) b
theorem nAxis_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => nAxis (A d) (e d)) :=
  primary_cost (realPart_cost a) (imaginary_cost a) (scalar_cost a) (mAxis_cost a b)
theorem pulse_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => pulse (A d) (e d)) :=
  lambda_cost (realPart_cost a) (imaginary_cost a) (scalar_cost a) (mAxis_cost a b)
theorem xi_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => xi (A d) (e d)) :=
  longitude_cost ((mat_cost (nAxis_cost a b)).cell 0 1)
theorem incline_cost (a : Ok live A) (b : Ok live e) :
    Ok live (fun d => incline (A d) (e d)) :=
  pitch_cost (xi_cost a b) (mat_cost (nAxis_cost a b))
theorem tilt_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => tilt (A d) (e d)) :=
  pitch_cost b (mat_cost (mAxis_cost a b))

theorem twoBasis_cost {x y r t : D₀ → Circle}
    (a : Ok F x) (b : Ok F y) (c : Ok F r) (f : Ok F t) :
    Ok F (fun d => twoBasis (x d) (y d) (r d) (t d)) :=
  (a.basis c).kron (b.basis f)

theorem twist_cost {x y r t u : D₀ → Circle}
    (a : Ok F x) (b : Ok F y) (c : Ok F r) (f : Ok F t) (g : Ok F u) :
    Ok F (fun d => twist (x d) (y d) (r d) (t d) (u d)) := by
  have h := twoBasis_cost a b c f
  exact (h.mul (GateRun.zz_cost g)).mul h.adj

theorem gate_cost (a : Ok live A) (b : Ok live e) : Ok live (fun d => gate (A d) (e d)) :=
  twist_cost (xi_cost a b) b (incline_cost a b) (tilt_cost a b) (pulse_cost a b)
theorem endPair_cost (a : Ok live A) (b : Ok live e) :
    Ok live (fun d => endPair (A d) (e d)) :=
  ((gate_cost a b).adj.mul a).mul (gate_cost a b).adj

end SU8.OutputBoundary
