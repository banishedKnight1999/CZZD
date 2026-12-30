import SU8.ThirdPlane

/-! Pauli tensors in real coordinates. The normalized trace
recovers the outer product of their coefficient vectors. -/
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
def tensor (x y : V 3) := mat x ⊗ₖ mat y
def axis (i : Fin 3) : V 3 := Pi.single i 1
def col (H : Pair) (j : Fin 3) : V 3 :=
  fun i => ((tensor (axis i) (axis j) * H).trace.re / 4)

theorem mat_axis {A : Single} (h : Axis A) : vec A ⬝ᵥ vec A = 1 := by
  have e := h.2
  rw [← vec_eq h.1,mat,sigma_det] at e
  rw [neg_inj] at e
  have f : (vec A 0)^2+(vec A 1)^2+(vec A 2)^2 = 1 := by exact_mod_cast e
  simpa [dotProduct,Fin.sum_univ_three,sq] using f

theorem mat_scale (a : ℝ) (x : V 3) : mat (a • x) = (a:ℂ) • mat x :=
  hom a _ _ _

theorem mat_add (x y : V 3) : mat (x+y) = mat x + mat y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,sigma] <;> ring

theorem mat_zero : mat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,sigma]

theorem tensor_scale (a : ℝ) (x y : V 3) : tensor (a • x) y = (a:ℂ) • tensor x y := by
  rw [tensor,mat_scale,smul_kronecker];rfl

theorem scale_tensor (a : ℝ) (x y : V 3) : tensor x (a • y) = (a:ℂ) • tensor x y := by
  rw [tensor,mat_scale,kronecker_smul];rfl

theorem tensor_adj_eq (x y : V 3) : (tensor x y)ᴴ = tensor x y := by
  have h (x : V 3) : (mat x)ᴴ = mat x := (sigma_vec _ _ _).1
  rw [tensor,tensor_adj,h,h]

theorem tensor_tr (x y : V 3) : trace (tensor x y) = 0 := by
  rw [tensor,trace_kronecker,show trace (mat x) = 0 from (sigma_vec _ _ _).2,zero_mul]

theorem tensor_dot (x y p q : V 3) :
    trace (tensor x y * tensor p q) = 4 * (↑(x ⬝ᵥ p):ℂ) * ↑(y ⬝ᵥ q) := by
  rw [tensor,tensor,← mul_kronecker_mul,trace_kronecker,PauliVector.trace_mul,
    PauliVector.trace_mul]
  ring

theorem axis_dot (i : Fin 3) (x : V 3) : axis i ⬝ᵥ x = x i := by
  simp [axis,dotProduct,Pi.single_apply]

theorem col_tensor (x y : V 3) (j : Fin 3) : col (tensor x y) j = y j • x := by
  funext i
  simp [col,tensor_dot,axis_dot]
  ring

end SU8.OutputBoundary
