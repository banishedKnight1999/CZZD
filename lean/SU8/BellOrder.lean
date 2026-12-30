import SU8.PhaseTestCosts

/-! Choose the first qualifying Cartan coordinate by a proper
cyclic permutation. The two real orthogonal factors move with it. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.BellOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.CompiledCartan SU8.RightPlane SU8.LeftBorder SU8.Marker SU8.OrderedBasis
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
structure Chart where
  L : M4
  R : M4
  x : Circle
  y : Circle
  z : Circle

def Chart.fields (a : Chart) := (a.L,a.R,a.x,a.y,a.z)
instance chartCoordinates : Coordinates Chart where
  check F q := Ok F (fun d => (q d).fields)
  substitute e h := h.pull e

structure Correct (W : M4) (a : Chart) : Prop where
  left : Rotation4 a.L
  right : Rotation4 a.R
  identify : W = a.L * diagonal (signs a.x a.y a.z) * a.R

def raw (W : M4) (h : Special W) : Chart :=
  let z := coordinates W h
  ⟨leftO W h,rightO W h,z 0,z 1,z 2⟩

def advance (a : Chart) : Chart := ⟨a.L * LeftBorder.shift,LeftBorder.shiftᴴ * a.R,a.y,a.z,a.x⟩
def choose (f : Circle → ℝ) (a : Chart) : Chart :=
  if f a.x = 0 then advance a else if f a.y = 0 then advance (advance a) else a

variable {W : M4} {a : Chart} {f : Circle → ℝ}

theorem raw_ok (h : Special W) : Correct W (raw W h) := by
  have e : phases W h = display (coordinates W h) := angles_eq (phase_special h)
  have b := bell_factor h
  rw [phaseMatrix,e] at b
  exact ⟨left_rot h,right_rot h,b⟩

theorem Correct.advance_ok (t : Correct W a) : Correct W (advance a) := by
  refine ⟨rot_mul t.left shift_rotation,rot_mul (rot_adj shift_rotation) t.right,?_⟩
  simp only [advance]
  rw [t.identify,Matrix.mul_assoc a.L LeftBorder.shift,← shift_signs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc LeftBorder.shift LeftBorder.shiftᴴ,shift_rotation.un.right,Matrix.one_mul]

theorem Correct.choose_ok (t : Correct W a) (f : Circle → ℝ) : Correct W (choose f a) := by
  unfold choose
  split
  · exact t.advance_ok
  split
  · exact t.advance_ok.advance_ok
  exact t

theorem last (h : f a.x=0 ∨ f a.y=0 ∨ f a.z=0) : f (choose f a).z = 0 := by
  unfold choose
  split
  · assumption
  split
  · assumption
  exact (h.resolve_left (by assumption)).resolve_left (by assumption)

theorem shift_cost (F : Domain D₀) : Ok F (fun _ => LeftBorder.shift) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Ok.zero F ℂ | exact Ok.one F ℂ

end SU8.BellOrder
