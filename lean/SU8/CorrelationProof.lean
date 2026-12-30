import SU8.SingleCorrelation
import SU8.ObservableBalance

/-! Derive the single-product form from the commuting blocks.
The diagonalizer is used only in this proof. The circuit will recover
the product from its first nonzero row in the original coordinates. -/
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
def xz (k : Circle) := re2 k • std 2
def xx (k : Circle) := (-im2 k) • std 0

theorem positive_axis (k : Circle) :
    y k * pauliZ * (y k)ᴴ = mat (xz k) + mat (xx k) := by
  have e := axis_form oneC k
  simp only [basis,rotZ_one,Matrix.one_mul] at e
  rw [show y k = frame (rotY k) from rfl,e,xz,xx,mat_scale,mat_scale,std_z]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oneC,pauliZ,mat,sigma,std,OutputBoundary.axis,Pi.single_apply,re2,im2]

theorem negative_axis (k : Circle) :
    (y k)ᴴ * pauliZ * ((y k)ᴴ)ᴴ = mat (xz k) - mat (xx k) := by
  rw [Sectors.y_adj,positive_axis]
  simp [xz,xx,re2,im2,Reconstruct.flip,mat_scale,sub_eq_add_neg]
  module

theorem sy_shape (k : Circle) : sy k * ZI * (sy k)ᴴ = shape (xz k) (xx k) (std 2) := by
  have e := pair_to_subspace 1 k
  rw [one_kronecker_one,Matrix.one_mul,Matrix.one_mul,Matrix.one_mul,
    positive_axis,negative_axis] at e
  rw [projection,e]

theorem sy_term (k : Circle) : SingleTerm (sy k * ZI * (sy k)ᴴ) (xz k) (xx k) (std 2) := by
  refine ⟨sy_shape k,?_,?_,by simp [std_dot]⟩
  · simp [xz,xx,smul_dotProduct,dotProduct_smul,std_dot]
  have h : Complex.normSq (k.val*k.val) = 1 := by
    rw [← Complex.sq_norm,norm_mul,k.property,one_mul,one_pow]
  rw [← show _ = Complex.normSq (k.val*k.val) from (Complex.normSq_apply _).symm] at h
  simpa only [xz,xx,smul_dotProduct,dotProduct_smul,std_dot,if_true,smul_eq_mul,
    mul_one,neg_mul_neg,re2,im2] using h

theorem with_basis (F' : Single) (u : F' ∈ SU B) (k : Circle) :
    ∃ a c d : V 3, SingleTerm
      (FinalEdge.H (F' * y k * pauliZ * (F' * y k)ᴴ)
        (F' * (y k)ᴴ * pauliZ * (F' * (y k)ᴴ)ᴴ)) a c d := by
  rw [pair_to_subspace]
  have h := (sy_term k).move (uu u) one_unit
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact ⟨_,_,_,h⟩

theorem single_product (h : Reflect W) (e : part W 1 1 = -part W 0 0) :
    ∃ a c d : V 3, SingleTerm W a c d := by
  obtain ⟨r,n,H,k,u,b⟩ := choose_basis h e
  obtain ⟨a,c,d,t⟩ := with_basis H u k
  rw [← b] at t
  have q := t.move one_unit (basis_unit r n)
  rw [move_eq (tensor_unit one_unit (basis_unit r n))] at q
  exact ⟨_,_,_,q⟩

end SU8.ControlledBasis
