import SU8.BoundaryAngles

/-! Solve the scalar and tensor equations together. The
anticommutator of the real tensor has no correlation term in the
zero-imaginary case. -/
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
def imag (Z : Pair) (t : ℝ) := (t:ℂ) • (1:Pair) + Z
def cancels (P' H D : Pair) (z : Circle) :=
  (re2 z:ℂ) • D = ((im2 z:ℂ)/2) • jordan P' H

theorem scalar_anti (a : Pure H) (m : V 3) :
    jordan (tensor (rowDir H) m) H = (2*(dotB H m (rowDir H):ℂ)) • (1:Pair) := by
  let x := rowDir H
  let y := columnDir H
  have b : jordan (tensor x m) H = (2 * (↑(m ⬝ᵥ y):ℂ)) • (1:Pair) := by
    have e := anti x m x y
    rw [show x ⬝ᵥ x=1 from row_unit H,Complex.ofReal_one,mul_one,
      QuaternionLift.cross_diagonal,show tensor 0 (cross m y)=0 by
        rw [tensor,mat_zero,zero_kronecker],smul_zero,sub_zero] at e
    exact congrArg (jordan (tensor x m)) (split a) |>.trans e
  have c : dotB H m x = m ⬝ᵥ y := by
    simp [dotB,coeff,b,trace_smul,trace_one]
    ring
  change jordan (tensor x m) H = (2*(dotB H m x:ℂ)) • (1:Pair)
  rw [b,c]

theorem cancel_zero (a : Pure H) (t : ℝ) (m : V 3) :
    cancels (tensor (primary H 0 t m) m) H (imag 0 t) (lambda H 0 t m) := by
  rw [primary,if_pos rfl,cancels,imag,add_zero,scalar_anti a,smul_smul,smul_smul]
  congr 1
  have e := one_zero H t m
  dsimp only at e
  rw [mul_comm _ (t:ℂ),← Complex.ofReal_mul,e,Complex.ofReal_mul]
  ring

theorem cancel_pair (d : Pure Z) (a : Z ≠ 0)
    (b : within (rowDir Z) (rightDir Z) H) (s : rightDir Z ⬝ᵥ m=0) (t : ℝ) :
    cancels (tensor (primary H Z t m) m) H (imag Z t) (lambda H Z t m) := by
  have v := value b (row_unit Z) (right_unit d a) (constraints a H t m).1 s
  obtain ⟨r,g⟩ := two_zeros d a H t m
  unfold cancels
  conv_lhs => rhs; unfold imag; rhs; rw [scaled d]
  rw [v,smul_add,smul_smul,smul_smul,smul_sub,smul_smul,smul_smul,
    mul_comm _ (t:ℂ),mul_comm _ (strength Z:ℂ),← Complex.ofReal_mul,← Complex.ofReal_mul,r,g,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_neg,joint]
  module

end SU8.OutputBoundary
