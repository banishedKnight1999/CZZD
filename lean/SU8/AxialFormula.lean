import SU8.RotationAxis

/-! The imaginary part of any representing quaternion is
parallel to the chosen axis. Its two planar coefficients give the
square of the required phase. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def along (r : Rv) (n : V 3) := n ⬝ᵥ tail r

theorem axial_square (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    along r n ^ 2 = tail r ⬝ᵥ tail r := by
  have e := congrArg (fun v => n ⬝ᵥ v) p
  simp only [rotation_formula,dotProduct_sub,dotProduct_add,dotProduct_smul,
    smul_eq_mul,(perpendicular (tail r) n).2,q,dotProduct_comm (tail r) n] at e
  unfold along
  linarith [split_square h]

theorem axial_tail (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    tail r = along r n • n := by
  have e := axial_square h p q
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (tail r) n,q]
  unfold along at e ⊢
  linarith

theorem meridian (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1)
    (e : n ⬝ᵥ u = 0) :
    rot r *ᵥ u = (r 0^2-along r n^2) • u + (-(2*r 0*along r n)) • cross n u := by
  have f : tail r ⬝ᵥ u = 0 := by rw [axial_tail h p q,smul_dotProduct,e,smul_zero]
  rw [rotation_formula,f,mul_zero,zero_smul,add_zero,← axial_square h p q,axial_tail h p q,
    cross_scale,smul_smul,neg_smul,sub_eq_add_neg]

def cosTurn (L : R3) (n : V 3) := tangent n ⬝ᵥ L *ᵥ tangent n
def sinTurn (L : R3) (n : V 3) := cross n (tangent n) ⬝ᵥ L *ᵥ tangent n

theorem coefficients (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    cosTurn (rot r) n = r 0^2 - along r n^2 ∧
    sinTurn (rot r) n = -(2*r 0*along r n) := by
  have t := tangent_properties n
  have a := area n (tangent n)
  rw [t.1,q,t.2] at a
  have e := (perpendicular n (tangent n)).2
  simp only [cosTurn,sinTurn,meridian h p q t.1,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (cross n (tangent n)) (tangent n),t.2,a,e]
  constructor <;> ring

end SU8.QuaternionLift
