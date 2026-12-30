import SU8.TensorColumnCosts

/-! A nonzero rank-one interaction has a positive amplitude.
For a unitary interaction both extracted directions have unit length. -/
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
def Pure (H : Pair) := ∃ x y : V 3, H = tensor x y
def strength (H : Pair) := len (columnDir H)
def rightDir (H : Pair) := normalized (columnDir H)
def joint (H : Pair) := tensor (rowDir H) (rightDir H)

theorem split (h : Pure H) : H = tensor (rowDir H) (columnDir H) := by
  obtain ⟨_,_,e⟩ := h
  exact decompose e

theorem scaled (h : Pure H) : H = (strength H:ℂ) • joint H := by
  refine (split h).trans ?_
  unfold tensor
  rw [PauliVector.factor (columnDir H),kronecker_smul];rfl

theorem dir_ne (h : Pure H) (a : H ≠ 0) : columnDir H ≠ 0 := by
  intro e
  have b := split h
  rw [e,tensor,mat_zero,kronecker_zero] at b
  exact a b

theorem strength_pos (h : Pure H) (a : H ≠ 0) : 0 < strength H :=
  len_pos (dir_ne h a)

theorem right_unit (h : Pure H) (a : H ≠ 0) : rightDir H ⬝ᵥ rightDir H = 1 :=
  normalized_unit (dir_ne h a)

theorem trace_one : trace (1:Pair) = 4 := by
  simp [trace,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem second_unit (h : Pure H) (a : Un H) : columnDir H ⬝ᵥ columnDir H = 1 := by
  have t := congrArg Matrix.trace (show Hᴴ * H = 1 from a)
  conv at t => lhs;rw [split h,tensor_adj_eq,tensor_dot,row_unit]
  rw [trace_one,Complex.ofReal_one,mul_one] at t
  have e : ((columnDir H ⬝ᵥ columnDir H:ℝ):ℂ) = 1 := by linear_combination t/4
  exact_mod_cast e

theorem strength_cost {A : Samples → Pair} (h : Ok live A) :
    Reg live (fun d => strength (A d)) := len_cost (columnDir_cost h)

theorem rightDir_cost {A : Samples → Pair} (h : Ok live A) :
    Ok live (fun d => rightDir (A d)) := normalized_cost (columnDir_cost h)

theorem joint_cost {A : Samples → Pair} (h : Ok live A) :
    Ok live (fun d => joint (A d)) := tensor_cost (rowDir_cost h) (rightDir_cost h)

end SU8.OutputBoundary
