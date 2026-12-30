import SU8.UnitMotion
import SU8.CoordinateLifts
import SU8.CodeTable

/-! Use quaternion lifts for the full and reduced gates and for
the two axes of the last gate. Their velocities are orthogonal. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def nFull (x : Full) := negative (fullEquiv x)
def nRed (x : Reduced) := negative (reducedEquiv x)
def nCircle (x : Circle) := negative (circleEquiv x)
def dFull (p : ℕ) (x : Full) := digits p (fullEquiv x)
def dRed (p : ℕ) (x : Reduced) := digits p (reducedEquiv x)
def dCircle (p : ℕ) (x : Circle) := digits p (circleEquiv x)
def fFull (p : ℕ) (x : Full) := D3 (dFull p x)
def fRed (p : ℕ) (x : Reduced) := D2 (dRed p x)
def fCircle (p : ℕ) (x : Circle) := D1 (dCircle p x)

def fullTravel (p : ℕ) (x : Full) :
    Local p 3 (frame x) (frame (fFull p x)) (nFull x) := by
  have w := fullLift.localMove p (fullEquiv x)
  rw [full_matrix,full_matrix,Equiv.symm_apply_apply] at w
  exact w

def redTravel (p : ℕ) (x : Reduced) :
    Local p 2 (zeroZ x) (zeroZ (fRed p x)) (nRed x) := by
  have w := reducedLift.localMove p (reducedEquiv x)
  rw [reduced_matrix,reduced_matrix,Equiv.symm_apply_apply] at w
  exact w

def yTravel (p : ℕ) (x : Circle) :
    Local p 1 (Y x) (Y (fCircle p x)) (nCircle x) := by
  have w := yLift.localMove p (circleEquiv x)
  rw [y_matrix,y_matrix,Equiv.symm_apply_apply] at w
  exact w

theorem yz_zero (a b c f : Fin 2 → ℝ) (h : ∑ i, a i * b i = 0) :
    (((Q (yLift.put a))ᴴ * Q (yLift.put b))ᴴ *
      (Q (zLift.put f) * (Q (zLift.put c))ᴴ)).trace = 0 := by
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    B,Fin.sum_univ_two]
  apply Complex.ext <;> simp [Q,yLift,zLift,spin,Complex.star_def,h] <;>
    (left;rw [add_comm,h])

def outputTravel (p : ℕ) (x y : Circle) :
    Local p 2 (Y x * rotZ y) (Y (fCircle p x) * rotZ (fCircle p y)) (nCircle x ^^ nCircle y) := by
  let l := yLift.localMove p (circleEquiv x)
  let r := zLift.localMove p (circleEquiv y)
  have h : ∀ t, ((l.curve.body t)ᴴ * r.curve.space t).trace = 0 :=
    fun t => yz_zero _ _ _ _ (tangent_perp p (circleEquiv x) t)
  have e := l.ends.mul r.ends
  simp only [y_matrix,z_matrix,Equiv.symm_apply_apply] at e
  exact ⟨_,e,l.speed.mul r.speed h,l.regular.mul r.regular⟩

end SU8.Rounding
