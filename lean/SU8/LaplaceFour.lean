import SU8.PolarPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Newton's identities in dimension four, with denominators
cleared, over an arbitrary coefficient ring. -/
open Matrix Polynomial SU8.PolarPolynomial
noncomputable section
namespace SU8.NewtonFour
set_option maxHeartbeats 4800000
set_option maxRecDepth 28000

variable {R : Type} [CommRing R]

theorem laplace (A : M 4 R) :
    A.det =
    A 0 0 * (A 1 1*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 1*A 3 3-A 2 3*A 3 1)+A 1 3*(A 2 1*A 3 2-A 2 2*A 3 1)) -
    A 0 1 * (A 1 0*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 2-A 2 2*A 3 0)) +
    A 0 2 * (A 1 0*(A 2 1*A 3 3-A 2 3*A 3 1)-A 1 1*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 1-A 2 1*A 3 0)) -
    A 0 3 * (A 1 0*(A 2 1*A 3 2-A 2 2*A 3 1)-A 1 1*(A 2 0*A 3 2-A 2 2*A 3 0)+A 1 2*(A 2 0*A 3 1-A 2 1*A 3 0)) := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three,submatrix_apply,
    show (0:Fin 4).succAbove (0:Fin 3) = 1 by rfl,
    show (0:Fin 4).succAbove (1:Fin 3) = 2 by rfl,
    show (0:Fin 4).succAbove (2:Fin 3) = 3 by rfl,
    show (1:Fin 4).succAbove (0:Fin 3) = 0 by rfl,
    show (1:Fin 4).succAbove (1:Fin 3) = 2 by rfl,
    show (1:Fin 4).succAbove (2:Fin 3) = 3 by rfl,
    show (2:Fin 4).succAbove (0:Fin 3) = 0 by rfl,
    show (2:Fin 4).succAbove (1:Fin 3) = 1 by rfl,
    show (2:Fin 4).succAbove (2:Fin 3) = 3 by rfl,
    show (3:Fin 4).succAbove (0:Fin 3) = 0 by rfl,
    show (3:Fin 4).succAbove (1:Fin 3) = 1 by rfl,
    show (3:Fin 4).succAbove (2:Fin 3) = 2 by rfl,
    show (0:Fin 3).succ = 1 by rfl,
    show (1:Fin 3).succ = 2 by rfl,
    show (2:Fin 3).succ = 3 by rfl]
  norm_num [show (3:Fin 4).val = 3 by rfl,show (2:Fin 4).val = 2 by rfl]
  ring

end SU8.NewtonFour
