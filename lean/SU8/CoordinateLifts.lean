import SU8.QuaternionMotion

/-! Embed the reduced sphere and the two rotation circles in
quaternion coordinates with their prescribed component order. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def fullLift : Lift 3 where
  put x := x
  neg _ := rfl
  dot _ _ := rfl
  der h := h

def reducedLift : Lift 2 where
  put a := ![a 0,a 1,a 2,0]
  neg x := by funext i;fin_cases i <;> simp
  dot x y := by simp [Fin.sum_univ_four,Fin.sum_univ_three]
  der h i := by
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    exact hasDerivAt_const _ _

def yLift : Lift 1 where
  put a := ![a 0,0,a 1,0]
  neg x := by funext i;fin_cases i <;> simp
  dot x y := by simp [Fin.sum_univ_four,Fin.sum_univ_two]
  der h i := by
    fin_cases i
    · exact h 0
    · exact hasDerivAt_const _ _
    · exact h 1
    exact hasDerivAt_const _ _

def zLift : Lift 1 where
  put a := ![a 0,0,0,a 1]
  neg x := by funext i;fin_cases i <;> simp
  dot x y := by simp [Fin.sum_univ_four,Fin.sum_univ_two]
  der h i := by
    fin_cases i
    · exact h 0
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    exact h 1

theorem full_matrix (x : Sphere 3) : Q (fullLift.put x.val) = frame (fullEquiv.symm x) := rfl

theorem reduced_matrix (x : Sphere 2) : Q (reducedLift.put x.val) = zeroZ (reducedEquiv.symm x) := by
  rw [z_eq]
  rfl

theorem y_matrix (x : Sphere 1) : Q (yLift.put x.val) = Y (circleEquiv.symm x) := by
  rw [y_eq]
  rfl

theorem z_matrix (x : Sphere 1) : Q (zLift.put x.val) = rotZ (circleEquiv.symm x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Q,spin,zLift,rotZ,circleEquiv,diagonal_apply,pick,Complex.star_def]

end SU8.Rounding
