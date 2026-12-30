import SU8.FirstColumn

/-! Read the nine Pauli coefficients and apply the ordered column
tests with exact zero decisions. -/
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
variable {A : D₀ → Pair} {a b : D₀ → V 3}
theorem axis_cost (F : Domain D₀) (i : Fin 3) : Ok F (fun _ => axis i) := by
  apply Ok.array; intro j
  by_cases h : j=i
  · subst j
    simp only [axis,Pi.single_eq_same]
    exact Ok.one F ℝ
  simp only [axis,Pi.single_eq_of_ne h]
  exact Ok.zero F ℝ

theorem tensor_cost (s : Ok F a) (t : Ok F b) : Ok F (fun d => tensor (a d) (b d)) :=
  (mat_cost s).kron (mat_cost t)

theorem col_cost (c : Ok F A) (j : Fin 3) : Ok F (fun d => col (A d) j) :=
  Ok.array fun i =>
    (((tensor_cost (axis_cost F i) (axis_cost F j)).mul c).trace.re.div (Reg.nat F 4)).ok

theorem projection_cost (c : Ok F A) (r : Ok F a) :
    Ok F (fun d => projection (A d) (a d)) :=
  Ok.array fun i => (dot_cost r (col_cost c i)).ok

theorem chosen_cost (c : Ok F A) : Ok F (fun d => chosen (A d)) := by
  have f (i : Fin 3) := col_cost c i
  have v := (f 0).eq (zero_cost F)
  have t := (f 1).eq (zero_cost F)
  apply (Ok.branch v (Ok.branch t (f 2) (f 1)) (f 0)).congr
  intro d
  unfold chosen first
  split_ifs <;> rfl

variable {L : Samples → Pair}

theorem rowDir_cost (h : Ok live L) : Ok live (fun d => rowDir (L d)) :=
  Ok.branch ((chosen_cost h).eq (zero_cost live)) (axis_cost live 0)
    (normalized_cost (chosen_cost h))

theorem columnDir_cost (h : Ok live L) : Ok live (fun d => columnDir (L d)) :=
  projection_cost h (rowDir_cost h)

end SU8.OutputBoundary
