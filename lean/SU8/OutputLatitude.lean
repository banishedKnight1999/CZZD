import SU8.BoundaryEquation

/-! Intersect the prescribed meridian with the plane normal
to the imaginary component on the second spectator. -/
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
def pole (η : Circle) : V 3 :=
  ![(η.val * η.val).im,(η.val * η.val).re,0]

def second (Z : Pair) (η : Circle) :=
  if Z=0 then axis 2 else normal (rightDir Z) (pole η)

theorem pole_ok {η : Circle} (h : pole η ⬝ᵥ m=0) :
    (conj (η.val*η.val) * mat m 0 1).im=0 := by
  simp [dotProduct,Fin.sum_univ_three,pole] at h
  simp [mat,sigma]
  linarith

theorem at_pole {η : Circle} (a : m ⬝ᵥ m=1) (h : pole η ⬝ᵥ m=0) :
    mat m = basis η (pitch η (mat m)) * pauliZ * (basis η (pitch η (mat m)))ᴴ := by
  have e := unit_mat a
  let w := η.val*η.val
  have r : w * conj w = 1 := (mul_comm _ _).trans (conj_unit (times η η))
  have t : (((conj w * mat m 0 1).re:ℝ):ℂ) = conj w * mat m 0 1 :=
    Complex.ext rfl (pole_ok h).symm
  apply fixed_eq
  apply polar_entry e.1.1 (axis_un e) e.1.2 η (conj w * mat m 0 1).re
  rw [t,← mul_assoc,r,one_mul]

theorem second_unit_axis (Z : Pair) (η : Circle) :
    second Z η ⬝ᵥ second Z η=1 ∧ pole η ⬝ᵥ second Z η=0 := by
  unfold second
  split
  · rw [axis_dot,dotProduct_comm,axis_dot]
    simp [axis,pole]
  exact ⟨(normal_ok _ _).2,(normal_ok _ _).1.2⟩

theorem second_perp (a : Z ≠ 0) (η : Circle) : rightDir Z ⬝ᵥ second Z η = 0 := by
  rw [second,if_neg a]
  exact (normal_ok _ _).1.1

theorem pole_cost {t : D₀ → Circle} (h : Ok F t) : Ok F (fun d => pole (t d)) := by
  apply Ok.array;intro i;fin_cases i
  · exact (h.val.mul h.val).im.ok
  · exact (h.val.mul h.val).re.ok
  exact Ok.zero F ℝ

theorem second_cost {A : Samples → Pair} {t : Samples → Circle} (a : Ok live A) (b : Ok live t) :
    Ok live (fun d => second (A d) (t d)) :=
  Ok.branch (a.eq (Ok.zero live Pair)) (axis_cost live 2)
    (normal_cost (rightDir_cost a) (pole_cost b))

end SU8.OutputBoundary
