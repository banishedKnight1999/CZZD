import SU8.ComputedEnds
import SU8.SectorFull

/-! Select the sixth-layer axis by projecting the standard basis
onto the intersection of the XZ plane with the plane perpendicular to b. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
def transverseY (x : V 3) := normal (OutputBoundary.axis 1) x
def realAngle (x : V 3) := pitch oneC (mat x)
def sumDiag (X : Pair) := part X 0 0 + part X 1 1
def localB (X : Pair) := (2:ℂ)⁻¹ • sumDiag X
def m6 (X : Pair) := transverseY (vec (localB X))
def sixth (X : Pair) := realAngle (m6 X)

theorem transverseY_ok (x : V 3) :
    transverseY x ⬝ᵥ transverseY x = 1 ∧ (transverseY x) 1 = 0 ∧ x ⬝ᵥ transverseY x = 0 := by
  obtain ⟨⟨a,b⟩,g⟩ := normal_ok (OutputBoundary.axis 1) x
  rw [axis_dot] at a
  exact ⟨g,a,b⟩

theorem realAngle_ok (a : x ⬝ᵥ x = 1) (h : x 1=0) :
    mat x = y (realAngle x) * pauliZ * (y (realAngle x))ᴴ := by
  have t : pole oneC ⬝ᵥ x = 0 := by simp [OutputBoundary.pole,oneC,dotProduct,Fin.sum_univ_three,h]
  simpa only [basis,rotZ_one,Matrix.one_mul] using at_pole a t

theorem y6 (X : Pair) :
    mat (m6 X) = y (sixth X) * pauliZ * (y (sixth X))ᴴ :=
  realAngle_ok (transverseY_ok _).1 (transverseY_ok _).2.1

theorem sum_vec (h : Reflect X) : Vec (sumDiag X) := by
  constructor
  · rw [sumDiag,conjTranspose_add,h.hpart,h.hpart]
  rw [sumDiag,trace_add,← part_trace,h.tr]

theorem localB_vec (h : Reflect X) : Vec (localB X) := by
  constructor
  · simp [localB,conjTranspose_smul,Complex.star_def,(sum_vec h).1]
  rw [localB,trace_smul,(sum_vec h).2,smul_zero]

theorem b_orthogonal (h : Reflect X) : trace (sumDiag X * mat (m6 X)) = 0 := by
  have t : trace (localB X * mat (m6 X)) = 0 := by
    rw [← vec_eq (localB_vec h),PauliVector.trace_mul,
      show vec (localB X) ⬝ᵥ m6 X = 0 from (transverseY_ok _).2.2,Complex.ofReal_zero,mul_zero]
  rw [localB,Matrix.smul_mul,trace_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

end SU8.ControlledBasis
