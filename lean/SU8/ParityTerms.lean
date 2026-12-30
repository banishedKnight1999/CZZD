import SU8.InteractionParts

/-! The two parity blocks give the four real coefficients of
the conjugated interaction. Their row norms handle the zero case. -/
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
def xPart (a b : ℂ) := -(a.re+b.re)/2
def yPart (a b : ℂ) := (a.re-b.re)/2
def zPart (a b : ℂ) := (a.im-b.im)/2
def tPart (a b : ℂ) := (a.im+b.im)/2

def along (j : Fin 3) (a : ℝ) := (a:ℂ) • tensor (axis j) (axis j)
def bareForm (a b : ℂ) := expand
  (along 0 (xPart a b)+along 1 (yPart a b)) (tPart a b) (along 2 (zPart a b))

theorem bare_eq (a b : ℂ) : LeftBorder.parity (plain a) (plain b) = bareForm a b := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [bareForm,expand,along,tensor,mat,sigma,axis,Pi.single_apply,xPart,yPart,zPart,tPart,
      LeftBorder.parity,plain,kroneckerMap_apply,Matrix.one_apply] <;> first | ring1 | (rw [if_neg (by decide)];rfl)

theorem norms {a b : ℂ} (h : Un (LeftBorder.parity (plain a) (plain b))) :
    a.re^2+a.im^2 = 1 ∧ b.re^2+b.im^2 = 1 := by
  have e (i : B) := congrArg (fun M : Pair => (M (0,i) (0,i)).re)
    (show (LeftBorder.parity (plain a) (plain b))ᴴ * LeftBorder.parity (plain a) (plain b) = 1 from h)
  have x := e 0
  have y := e 1
  simp [LeftBorder.parity,plain,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Complex.star_def] at x y
  constructor <;> nlinarith

theorem xy_zero {a b : ℂ} (h : Un (LeftBorder.parity (plain a) (plain b))) (e : zPart a b=0) :
    xPart a b=0 ∨ yPart a b=0 := by
  obtain ⟨r,s⟩ := norms h
  have t : a.im=b.im := by unfold zPart at e;linarith
  rw [t] at r
  unfold xPart yPart
  apply mul_eq_zero.mp
  linear_combination (s-r)/4

end SU8.OutputBoundary
