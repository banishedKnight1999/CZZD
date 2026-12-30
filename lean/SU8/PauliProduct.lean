import SU8.PauliTensor
import SU8.TwoNormals

/-! Multiplying two Pauli tensors reduces their anticommutator
to a scalar and a product of cross products. -/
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
theorem cross_neg (x y : V 3) : cross y x = -cross x y := by
  funext i;fin_cases i <;> simp [cross] <;> ring

theorem prod (x y : V 3) :
    mat x * mat y = ((x ⬝ᵥ y:ℝ):ℂ) • (1:Single) + Complex.I • mat (cross x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat,cross,sigma,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      dotProduct,Fin.sum_univ_three] <;> ring

theorem prod_rev (x y : V 3) :
    mat y * mat x = ((x ⬝ᵥ y:ℝ):ℂ) • (1:Single) - Complex.I • mat (cross x y) := by
  rw [prod,dotProduct_comm y x,cross_neg x y,show -cross x y = (-1:ℝ) • cross x y by simp,
    mat_scale]; simp [sub_eq_add_neg]

theorem tensor_sq (h : x ⬝ᵥ x = 1) (g : y ⬝ᵥ y = 1) : tensor x y * tensor x y = 1 := by
  simp [tensor,← mul_kronecker_mul,prod,h,g,QuaternionLift.cross_diagonal,mat_zero,one_kronecker_one]

theorem neg_kronecker (A B' : Single) : (-A) ⊗ₖ B' = -(A ⊗ₖ B') := by
  ext i j; simp [kroneckerMap_apply]
theorem kronecker_neg (A B' : Single) : A ⊗ₖ (-B') = -(A ⊗ₖ B') := by
  ext i j; simp [kroneckerMap_apply]

theorem tensor_comm (r : x ⬝ᵥ p = 0) (s : y ⬝ᵥ q = 0) :
    tensor x y * tensor p q = tensor p q * tensor x y := by
  rw [tensor,tensor,← mul_kronecker_mul,← mul_kronecker_mul,prod x p,prod y q,
    prod_rev x p,prod_rev y q,r,s]
  simp [neg_kronecker,kronecker_neg]

theorem anti (x y u v : V 3) :
    tensor x y * tensor u v + tensor u v * tensor x y =
    (2 * (↑(x ⬝ᵥ u):ℂ) * ↑(y ⬝ᵥ v)) • (1:Pair) -
      (2:ℂ) • tensor (cross x u) (cross y v) := by
  rw [tensor,tensor,← mul_kronecker_mul,← mul_kronecker_mul,prod x u,prod y v,
    prod_rev x u,prod_rev y v]
  simp only [sub_eq_add_neg,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,
    neg_kronecker,kronecker_neg,smul_neg,smul_smul,Complex.I_mul_I,neg_smul,
    one_smul,one_kronecker_one,tensor]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq

end SU8.OutputBoundary
