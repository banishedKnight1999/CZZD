import SU8.PlaneConstraint

/-! Rotate the three Pauli coordinates by the same local gate.
This preserves all dot products, including repeated-axis cases. -/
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
def push (A : Single) (x : V 3) := vec (cov Aᴴ (mat x))

theorem push_mat {A : Single} (h : Un A) (x : V 3) :
    mat (push A x) = A * mat x * Aᴴ := by
  rw [push,vec_eq (vec_cov h.adj (show Vec (mat x) from sigma_vec _ _ _)),cov,conjTranspose_conjTranspose]

theorem push_orth {A : Single} (h : Un A) (x y : V 3) :
    push A x ⬝ᵥ push A y = x ⬝ᵥ y := by
  have e := orth_cov h.adj (mat x) (mat y)
  simp only [cov,conjTranspose_conjTranspose] at e
  rw [← push_mat h,← push_mat h,PauliVector.trace_mul,PauliVector.trace_mul] at e
  simpa using e

theorem push_tensor {A B' : Single} (a : Un A) (b : Un B') (x y : V 3) :
    (A ⊗ₖ B') * tensor x y * (A ⊗ₖ B')ᴴ = tensor (push A x) (push B' y) := by
  rw [tensor,tensor,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,push_mat a,push_mat b]

def pauli (A : Single) (i : Fin 3) := push A (axis i)

theorem pauli_dot {A : Single} (a : Un A) (i j : Fin 3) :
    pauli A i ⬝ᵥ pauli A j = if i=j then 1 else 0 := by
  rw [pauli,pauli,push_orth a,axis_dot]
  simp [axis,Pi.single_apply]

theorem pauli_unit {A : Single} (a : Un A) (i : Fin 3) :
    pauli A i ⬝ᵥ pauli A i = 1 := by rw [pauli_dot a,if_pos rfl]

def component (A B' : Single) (i : Fin 3) (a : ℝ) :=
  (a:ℂ) • tensor (pauli A i) (pauli B' i)

theorem component_tr (A B' : Single) (i : Fin 3) (a : ℝ) : (component A B' i a).trace = 0 := by
  rw [component,trace_smul,tensor_tr,smul_zero]

theorem component_adj (A B' : Single) (i : Fin 3) (a : ℝ) :
    (component A B' i a)ᴴ = component A B' i a := by
  rw [component,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,tensor_adj_eq]

theorem component_pure (A B' : Single) (i : Fin 3) (a : ℝ) : Pure (component A B' i a) :=
  ⟨a • pauli A i,pauli B' i,(tensor_scale _ _ _).symm⟩

end SU8.OutputBoundary
