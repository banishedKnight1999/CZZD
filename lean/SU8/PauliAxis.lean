import SU8.PauliSplit

/-! The chosen direction diagonalizes the rotation. The
component of the rotated traceless matrix along Z is zero. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
variable {x y : V 3} {H U : Single}
def axes (U H : Single) := freeBasis (along U H)

theorem axes_special (U H : Single) : axes U H ∈ SU B := free_su _

theorem axes_diag (U H : Single) : cov (axes U H) (along U H) = pauliZ := by
  have h := along_axis U H
  exact free_diag h.1.1 (axis_un h) h.1.2

theorem diagonal_turn (z : Circle) : RightTilt.turn z.val.re z.val.im pauliZ = rotZ z := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [RightTilt.turn,pauliZ,rotZ,pick,Matrix.one_apply,Complex.star_def]

theorem axes_rotation (u : U ∈ SU B) (H : Single) :
    cov (axes U H) U = rotZ (phase U) := by
  have h := axes_diag U H
  have g : (axes U H)ᴴ * axes U H = 1 := uu (axes_special U H)
  have e : cov (axes U H) U = RightTilt.turn (cosine U) (sine U) pauliZ := by
    apply (congrArg (cov (axes U H)) (turn_eq u H)).trans
    rw [← h]
    simp only [cov,RightTilt.turn,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,g]
  rw [e,← diagonal_turn,phase_eq u]
  simp

theorem axes_orthogonal (u : U ∈ SU B) (v : Vec H)
    (p : (trace (U * H)).im = 0) : cov (axes U H) H 0 0 = 0 := by
  have a := uu (axes_special U H)
  have e := orthogonal u v p
  rw [← cov_trace a,cov_mul a,axes_diag,(RightAlignment.entries _).2] at e
  have t := (cov_trace a H).trans v.2
  rw [tr2] at t
  linear_combination e/2 + t/2

theorem scalar_matrix (u : U ∈ SU B) (t : spinVec U = 0) :
    U = (cosine U:ℂ) • (1:Single) := by
  refine (turn_eq u 0).trans ?_
  simp [RightTilt.turn,sine,t,len]

theorem scalar_sign (u : U ∈ SU B) (t : spinVec U = 0) :
    U = 1 ∨ U = -1 := by
  have h := unit_angle u
  simp [sine,t,len] at h
  have e := scalar_matrix u t
  rcases h with a|a
  · left;simpa [a] using e
  right;simpa [a] using e

end SU8.PauliVector
