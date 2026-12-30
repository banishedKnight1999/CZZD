import SU8.ComputedEnds
import SU8.SectorFull

/-! One local term and one product account for the entire
observable once the sixth-layer angle has removed the second local term. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
def shape (x u v : V 3) := (mat x ⊗ₖ (1:Single)) + OutputBoundary.tensor u v

structure SingleTerm (X : Pair) (x u v : V 3) : Prop where
  eq : X = shape x u v
  orth : x ⬝ᵥ u = 0
  norm : x ⬝ᵥ x + u ⬝ᵥ u = 1
  right : v ⬝ᵥ v = 1

theorem shape_move (a : Un U) (b : Un V') (x u v : V 3) :
    (U ⊗ₖ V') * shape x u v * (U ⊗ₖ V')ᴴ =
    shape (push U x) (push U u) (push V' v) := by
  rw [shape,shape,Matrix.mul_add,Matrix.add_mul,push_tensor a b,tensor_adj,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,b.right,push_mat a]

theorem SingleTerm.move (s : SingleTerm X x u v) (a : Un U) (b : Un V') :
    SingleTerm ((U ⊗ₖ V') * X * (U ⊗ₖ V')ᴴ) (push U x) (push U u) (push V' v) where
  eq := by rw [s.eq,shape_move a b]
  orth := by rw [push_orth a,s.orth]
  norm := by rw [push_orth a,push_orth a,s.norm]
  right := by rw [push_orth b,s.right]

def std (i : Fin 3) := OutputBoundary.axis i
theorem std_dot (i j : Fin 3) : std i ⬝ᵥ std j = if i=j then 1 else 0 := by
  rw [std,std,axis_dot];simp [OutputBoundary.axis,Pi.single_apply]

theorem std_z : mat (std 2) = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,sigma,std,OutputBoundary.axis,Pi.single_apply,pauliZ]

theorem projection (x u : V 3) :
    shape x u (std 2) = FinalEdge.H (mat x + mat u) (mat x - mat u) := by
  rw [shape,OutputBoundary.tensor,std_z,FinalEdge.H]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases j <;> fin_cases l <;>
    simp [pzero,pone,pauliZ,kroneckerMap_apply,Matrix.one_apply,sub_eq_add_neg]

theorem move_eq {X U : Pair} (a : Un U) : U * (Uᴴ * X * U) * Uᴴ = X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a.right,Matrix.one_mul,
    Matrix.mul_assoc,a.right,Matrix.mul_one]

end SU8.ControlledBasis
