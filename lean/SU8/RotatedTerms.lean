import SU8.ParityTerms
import SU8.PauliFrame

/-! Local conjugation rotates the real and imaginary tensors in
the same two bases. If the imaginary tensor vanishes, only one real
component can remain. -/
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
variable {A B' : Single} {a b : ℂ}

def horizontal (A B' : Single) (a b : ℂ) :=
  component A B' 0 (xPart a b) + component A B' 1 (yPart a b)

def longitudinal (A B' : Single) (a b : ℂ) :=
  component A B' 2 (zPart a b)

theorem rotated_terms (f : Un A) (g : Un B') (a b : ℂ) :
    (A ⊗ₖ B') * LeftBorder.parity (plain a) (plain b) * (A ⊗ₖ B')ᴴ =
      expand (horizontal A B' a b) (tPart a b) (longitudinal A B' a b) := by
  rw [bare_eq]
  have t := (tensor_unit f g).right
  simp only [bareForm,expand,OutputBoundary.along,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,push_tensor f g,Matrix.mul_one,t]
  rfl

theorem h_adj (A B' : Single) (a b : ℂ) : (horizontal A B' a b)ᴴ = horizontal A B' a b := by
  rw [horizontal,conjTranspose_add,component_adj,component_adj]

theorem h_tr (A B' : Single) (a b : ℂ) : (horizontal A B' a b).trace = 0 := by
  rw [horizontal,trace_add,component_tr,component_tr,zero_add]

theorem z_zero (f : Un A) (g : Un B') (h : longitudinal A B' a b = 0) : zPart a b = 0 := by
  have t := tensor_sq (pauli_unit f 2) (pauli_unit g 2)
  have ne : tensor (pauli A 2) (pauli B' 2) ≠ 0 := by
    intro e
    rw [e,Matrix.zero_mul] at t
    exact zero_ne_one t
  exact_mod_cast (smul_eq_zero.mp h).resolve_right ne

theorem h_pure (f : Un A) (g : Un B') (u : Un (LeftBorder.parity (plain a) (plain b)))
    (h : longitudinal A B' a b = 0) : Pure (horizontal A B' a b) := by
  rcases xy_zero u (z_zero f g h) with i|i
  · rw [horizontal,i,show component A B' 0 0 = 0 by simp [component],zero_add]
    exact component_pure _ _ _ _
  rw [horizontal,i,show component A B' 1 0 = 0 by simp [component],add_zero]
  exact component_pure _ _ _ _

end SU8.OutputBoundary
