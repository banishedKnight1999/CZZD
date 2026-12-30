import SU8.PauliProduct
import SU8.PureTensor

/-! On the two perpendicular planes the cross products are
parallel to the two normals. Only one scalar condition remains. -/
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
def within (p q : V 3) (H : Pair) :=
  ∀ n m : V 3, p ⬝ᵥ n = 0 → q ⬝ᵥ m = 0 → ∃ a b : ℝ,
    tensor n m * H + H * tensor n m =
      (2 * (a:ℂ)) • (1:Pair) - (2 * (b:ℂ)) • tensor p q

theorem within_add (a : within p q H) (b : within p q K) : within p q (H+K) := by
  intro n m hn hm
  obtain ⟨r,s,e⟩ := a n m hn hm
  obtain ⟨t,z,f⟩ := b n m hn hm
  refine ⟨r+t,s+z,?_⟩
  rw [Matrix.mul_add,Matrix.add_mul,add_add_add_comm,e,f,Complex.ofReal_add,Complex.ofReal_add]
  module

theorem within_tensor (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hu : p ⬝ᵥ u = 0) (hv : q ⬝ᵥ v = 0) : within p q (tensor u v) := by
  intro n m r s
  have line {a b c : V 3} (g : a ⬝ᵥ a = 1) (i : a ⬝ᵥ b = 0) (j : a ⬝ᵥ c = 0) :
      cross b c = (a ⬝ᵥ cross b c) • a := by
    have a0 : a ≠ 0 := by intro e;simp [e] at g
    have z : cross a (cross b c) = 0 := by rw [triple,i,j,zero_smul,zero_smul,sub_self]
    simpa [g] using dep z a0
  refine ⟨(n ⬝ᵥ u)*(m ⬝ᵥ v),(p ⬝ᵥ cross n u)*(q ⬝ᵥ cross m v),?_⟩
  rw [anti,line hp r hu,line hq s hv,tensor_scale,scale_tensor,smul_smul,smul_smul,
    dotProduct_smul,dotProduct_smul,hp,hq,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    Complex.ofReal_mul,Complex.ofReal_mul]
  module

theorem collinear {a : ℝ} (g : tensor p q = (a:ℂ) • tensor u v)
    (h : p ⬝ᵥ p = 1) (i : q ⬝ᵥ q = 1) :
    (∀ x, u ⬝ᵥ x = 0 → p ⬝ᵥ x = 0) ∧ (∀ x, v ⬝ᵥ x = 0 → q ⬝ᵥ x = 0) := by
  have t (x y : V 3) := congrArg (fun M : Pair => trace (tensor x y * M)) g
  simp only [tensor_dot,Matrix.mul_smul,trace_smul,smul_eq_mul] at t
  constructor
  · intro x r
    have e := t x q
    simpa [i,dotProduct_comm x u,r,dotProduct_comm x p] using e
  intro y r
  have e := t p y
  simpa [h,dotProduct_comm y v,r,dotProduct_comm y q] using e

end SU8.OutputBoundary
