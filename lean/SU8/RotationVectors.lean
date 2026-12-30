import SU8.RealSelection
import SU8.MarkCartan

/-! The action on the imaginary quaternions, with the sign
convention of the manuscript. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def cross (x y : V 3) : V 3 :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

theorem perpendicular (x y : V 3) : x ⬝ᵥ cross x y = 0 ∧ y ⬝ᵥ cross x y = 0 := by
  constructor <;> simp [dotProduct,cross,Fin.sum_univ_three] <;> ring

theorem area (x y : V 3) :
    cross x y ⬝ᵥ cross x y = (x ⬝ᵥ x)*(y ⬝ᵥ y) - (x ⬝ᵥ y)^2 := by
  simp [dotProduct,cross,Fin.sum_univ_three]
  ring

theorem cross_scale (a : ℝ) (x y : V 3) : cross (a • x) y = a • cross x y := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem cross_diagonal (x : V 3) : cross x x = 0 := by
  funext i
  fin_cases i <;> simp [cross,mul_comm]

def tail (r : Rv) : V 3 := fun i => r i.succ

theorem split_square (h : unitVec r) : r 0 ^ 2 + tail r ⬝ᵥ tail r = 1 := by
  simp [tail,dotProduct,Fin.sum_univ_three]
  linarith [vec_unit h]

theorem rotation_formula (r : Rv) (x : V 3) :
    rot r *ᵥ x = (r 0^2 - tail r ⬝ᵥ tail r) • x +
      (2 * (tail r ⬝ᵥ x)) • tail r - (2 * r 0) • cross (tail r) x := by
  funext i
  fin_cases i <;>
    simp [mulVec,rot,orth,tail,dotProduct,cross,Fin.sum_univ_three] <;> ring

theorem fixed_tail (h : unitVec r) : rot r *ᵥ tail r = tail r := by
  rw [rotation_formula,cross_diagonal,smul_zero,sub_zero,← add_smul,
    show r 0^2 - tail r ⬝ᵥ tail r + 2 * (tail r ⬝ᵥ tail r) = 1 by linarith [split_square h],
    one_smul]

theorem scalar_rotation (h : unitVec r) (e : tail r = 0) (x : V 3) :
    rot r *ᵥ x = x := by
  have b := split_square h
  rw [e,zero_dotProduct,add_zero] at b
  rw [rotation_formula,e,zero_dotProduct,sub_zero,b,one_smul,smul_zero,add_zero]
  have t : cross 0 x = 0 := by simpa using cross_scale 0 x x
  rw [t,smul_zero,sub_zero]

end SU8.QuaternionLift
