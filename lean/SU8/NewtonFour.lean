import SU8.LaplaceFour

/-! Newton's identities in dimension four, with denominators
cleared, over an arbitrary coefficient ring. -/
open Matrix Polynomial SU8.PolarPolynomial
noncomputable section
namespace SU8.NewtonFour
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

variable {R : Type} [CommRing R]

def pair (A : M 4 R) (i j : Fin 4) := A i i*A j j-A i j*A j i

def triple (A : M 4 R) (i j k : Fin 4) :=
  A i i * pair A j k - A i j * (A j i*A k k-A j k*A k i) +
    A i k * (A j i*A k j-A j j*A k i)

def second (A : M 4 R) :=
  pair A 0 1 + pair A 0 2 + pair A 0 3 + pair A 1 2 + pair A 1 3 + pair A 2 3

def third (A : M 4 R) :=
  triple A 0 1 2 + triple A 0 1 3 + triple A 0 2 3 + triple A 1 2 3

theorem second_eq (A : M 4 R) :
    2 * second A = A.trace^2 - (A*A).trace := by
  simp only [second,pair,trace,diag_apply,Fin.sum_univ_four,mul_apply]
  ring

theorem third_eq (A : M 4 R) :
    6 * third A = A.trace^3-3*A.trace*(A*A).trace+2*(A*(A*A)).trace := by
  simp only [third,triple,pair,trace,diag_apply,Fin.sum_univ_four,mul_apply]
  ring

theorem expand (A : M 4 R) (z : R) :
    (z • (1 : M 4 R)-A).det = z^4 - z^3*A.trace + z^2*second A - z*third A + A.det := by
  rw [laplace,laplace]
  simp only [second,third,triple,pair,trace,diag_apply,Fin.sum_univ_four,sub_apply,smul_apply,
    smul_eq_mul,one_apply]
  simp (config := { decide := true }) only [ite_true,ite_false, mul_one, mul_zero]
  ring

theorem newton (A : M 4 R) (z : R) :
    6 * (z • (1 : M 4 R)-A).det =
      6 * (z^4 + A.det) - 6 * z^3 * A.trace +
      3 * z^2 * (A.trace^2 - (A*A).trace) -
      z * (A.trace^3-3*A.trace*(A*A).trace+2*(A*(A*A)).trace) := by
  rw [expand,← second_eq,← third_eq]
  ring

end SU8.NewtonFour
