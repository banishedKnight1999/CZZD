import SU8.BoundaryEquation
import SU8.ImaginaryRank

/-! The second linear constraint on the first spectator is the
determinant of the two equations for the doubled angle. The zero case
uses the first column of the real tensor. -/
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
def constraint (H Z : Pair) (t : ℝ) (m : V 3) : V 3 :=
  strength Z • gradient (coeff H 1 m) - t • gradient (coeff H (joint Z) m)
def primary (H Z : Pair) (t : ℝ) (m : V 3) :=
  if Z=0 then rowDir H else normal (rowDir Z) (constraint H Z t m)
def lambda (H Z : Pair) (t : ℝ) (m : V 3) :=
  let n := primary H Z t m
  if Z=0 then GateRun.double t (-(dotB H m n))
  else GateRun.double (strength Z) (kappa H (joint Z) m n)

variable {t : ℝ}
theorem primary_unit (H Z : Pair) (t : ℝ) (m : V 3) :
    primary H Z t m ⬝ᵥ primary H Z t m = 1 := by
  unfold primary
  split
  · exact row_unit _
  exact (normal_ok _ _).2

theorem constraints (h : Z ≠ 0) (H : Pair) (t : ℝ) (m : V 3) :
    let n := primary H Z t m
    rowDir Z ⬝ᵥ n = 0 ∧ strength Z * dotB H m n + t * kappa H (joint Z) m n = 0 := by
  rw [primary,if_neg h]
  have c := (normal_ok (rowDir Z) (constraint H Z t m)).1
  refine ⟨c.1,?_⟩
  have g := c.2
  conv at g => lhs; lhs; unfold constraint
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,grad,grad,smul_eq_mul,smul_eq_mul] at g
  dsimp only [dotB,kappa]
  linarith

def re2 (z : Circle) := (z.val*z.val).re
def im2 (z : Circle) := (z.val*z.val).im

theorem two_zeros (d : Pure Z) (h : Z ≠ 0) (H : Pair) (t : ℝ) (m : V 3) :
    let n := primary H Z t m
    let z := lambda H Z t m
    t * re2 z = dotB H m n * im2 z ∧ strength Z * re2 z = -kappa H (joint Z) m n * im2 z := by
  let n := primary H Z t m
  let z := lambda H Z t m
  have b : strength Z * re2 z + kappa H (joint Z) m n * im2 z = 0 := by
    unfold z lambda
    rw [if_neg h]
    exact GateRun.double_zero _ _
  have a : strength Z * dotB H m n + t * kappa H (joint Z) m n = 0 :=
    (constraints h H t m).2
  change t * re2 z = dotB H m n * im2 z ∧ _
  constructor
  · apply mul_left_cancel₀ (strength_pos d h).ne'
    linear_combination t*b - im2 z*a
  change strength Z * re2 z = -kappa H (joint Z) m n * im2 z
  linarith

theorem one_zero (H : Pair) (t : ℝ) (m : V 3) :
    let z := lambda H 0 t m
    t * re2 z = dotB H m (rowDir H) * im2 z := by
  simp only [lambda,primary,if_true,re2,im2]
  have e := GateRun.double_zero t (-dotB H m (rowDir H))
  dsimp only at e
  linarith

end SU8.OutputBoundary
