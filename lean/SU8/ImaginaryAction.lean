import SU8.QuaternionAction
import SU8.RotationCosts

/-! Recover the real three-dimensional rotation by acting on
the three imaginary basis quaternions after removing the image of one. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def components (X : Single) : V 3 := ![(X 0 1).im,(X 0 1).re,(X 0 0).im]

theorem components_identity (x : V 3) : components (imaginaryQ x) = x := by
  funext i
  fin_cases i <;> simp [components,imaginaryQ,quat,spin]

def imaginaryAction (T : Pair) : R3 := fun i j => components (relative T (Pi.single j 1)) i

theorem imaginary_action {A : Single} (a : A ∈ SU B) (h : unitVec r) :
    imaginaryAction (A ⊗ₖ quatW r) = rot r := by
  ext i j
  rw [imaginaryAction,local_relative a (quatW_su h),rotate_image,components_identity]
  simp [Matrix.mulVec,dotProduct,Pi.single_apply]

theorem fixed_exists {T : Pair} (h : IsLocal T) : Active (FixedSpace (imaginaryAction T)) := by
  obtain ⟨A,B',a,b,e⟩ := h
  obtain ⟨r,u,rfl⟩ := quatW_exists b
  rw [e,imaginary_action a u]
  exact fixed_active u

def fixedAxis (T : Pair) (h : IsLocal T) :=
  axis (imaginaryAction T) (fixed_exists h)

def plane (L : R3) (n : V 3) : ℂ :=
  (cosTurn L n:ℂ) - (sinTurn L n:ℂ)*Complex.I

def parameter (r : Rv) (n : V 3) : ℂ := (r 0 : ℂ) + (along r n:ℂ)*Complex.I

theorem parameter_square (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    parameter r n * parameter r n = plane (rot r) n := by
  obtain ⟨a,b⟩ := coefficients h p q
  rw [plane,a,b,parameter]
  push_cast
  linear_combination (along r n:ℂ)^2 * Complex.I_sq

theorem parameter_unit (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    ‖parameter r n‖ = 1 := by
  have e : ‖parameter r n‖^2 = 1 := by
    rw [Complex.sq_norm,parameter,Complex.normSq_add_mul_I,axial_square h p q,split_square h]
  nlinarith [norm_nonneg (parameter r n)]

theorem plane_unit {T : Pair} (h : IsLocal T) :
    ‖plane (imaginaryAction T) (fixedAxis T h)‖ = 1 := by
  obtain ⟨A,B',a,b,e⟩ := id h
  obtain ⟨r,u,g⟩ := quatW_exists b
  have k : imaginaryAction T = rot r := by rw [e,g,imaginary_action a u]
  have p : imaginaryAction T *ᵥ fixedAxis T h = fixedAxis T h ∧
      fixedAxis T h ⬝ᵥ fixedAxis T h = 1 := axis_properties (fixed_exists h)
  rw [k] at p ⊢
  rw [← parameter_square u p.1 p.2,norm_mul,parameter_unit u p.1 p.2,one_mul]

end SU8.QuaternionLift
