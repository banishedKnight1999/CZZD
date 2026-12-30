import SU8.SingleCorrelation

/-! Read a from the partial trace. After subtracting it, swap
the tensor factors before column selection so that d has unit length. -/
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
def oneBody (W : Pair) : Single := (2:ℂ)⁻¹ • (cut W 0 + cut W 1)
def aVec (W : Pair) := vec (oneBody W)
def swap (W : Pair) := W.submatrix Prod.swap Prod.swap
def rest (W : Pair) := swap (W - oneBody W ⊗ₖ (1:Single))
def dVec (W : Pair) := rowDir (rest W)
def cVec (W : Pair) := columnDir (rest W)

theorem oneBody_eq (s : SingleTerm W x u v) : oneBody W = mat x := by
  rw [s.eq,oneBody,shape,OutputBoundary.tensor]
  ext i j
  simp [cut,kroneckerMap_apply,mat,sigma]
  ring

theorem a_eq (s : SingleTerm W x u v) : aVec W = x := by
  rw [aVec,oneBody_eq s]
  funext i
  fin_cases i <;> simp [vec,mat,sigma]

theorem swap_tensor (u v : V 3) : swap (OutputBoundary.tensor u v) =
    OutputBoundary.tensor v u := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [swap,OutputBoundary.tensor,kroneckerMap_apply,mul_comm]

theorem swap_swap (W : Pair) : swap (swap W) = W := by
  ext ⟨i,j⟩ ⟨k,l⟩;rfl

theorem rest_eq (s : SingleTerm W x u v) : rest W = OutputBoundary.tensor v u := by
  rw [rest,oneBody_eq s,s.eq,shape,add_sub_cancel_left,swap_tensor]

theorem d_unit (W : Pair) : dVec W ⬝ᵥ dVec W=1 := row_unit _

theorem c_eq (s : SingleTerm W x u v) : cVec W = (dVec W ⬝ᵥ v) • u := by
  unfold cVec columnDir
  conv_lhs => lhs;rw [rest_eq s]
  exact project_tensor _ _ _

theorem computed_shape (s : SingleTerm W x u v) : W = shape (aVec W) (cVec W) (dVec W) := by
  have t : Pure (rest W) := ⟨v,u,rest_eq s⟩
  have e : rest W = OutputBoundary.tensor (dVec W) (cVec W) := OutputBoundary.split t
  have p := congrArg swap e
  rw [rest,swap_swap,swap_tensor,oneBody_eq s] at p
  rw [a_eq s,shape,← p,add_sub_cancel]

end SU8.ControlledBasis
