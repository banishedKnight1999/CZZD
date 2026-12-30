import SU8.PlaneConstraint

/-! The two scalar coefficients of the anticommutator are
normalized traces. These expressions are linear in the chosen axis. -/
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
def jordan (P' H : Pair) := P' * H + H * P'
def coeff (H Z : Pair) (m n : V 3) := ((jordan (tensor n m) H * Z).trace.re / 8)
def dotB (H : Pair) (m n : V 3) := coeff H 1 m n
def kappa (H Z : Pair) (m n : V 3) := -coeff H Z m n

def gradient (f : V 3 → ℝ) : V 3 := fun i => f (axis i)

theorem cadd (H Z : Pair) (m x y : V 3) :
    coeff H Z m (x+y) = coeff H Z m x + coeff H Z m y := by
  simp only [coeff,jordan,tensor,mat_add,add_kronecker,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re]
  ring

theorem cscale (H Z : Pair) (m n : V 3) (c : ℝ) :
    coeff H Z m (c • n) = c * coeff H Z m n := by
  simp only [coeff,jordan,tensor_scale,Matrix.smul_mul,Matrix.mul_smul,← smul_add,trace_smul,
    smul_eq_mul,Complex.re_ofReal_mul]
  ring

theorem grad (H Z : Pair) (m n : V 3) :
    gradient (coeff H Z m) ⬝ᵥ n = coeff H Z m n := by
  have e : n = n 0 • axis 0 + n 1 • axis 1 + n 2 • axis 2 := by
    funext j;fin_cases j <;> simp [axis,Pi.single_apply]
  conv_rhs => rw [e,cadd,cadd,cscale,cscale,cscale]
  simp only [gradient,dotProduct,Fin.sum_univ_three]
  ring

theorem read_coeff {P' : Pair} {a b : ℝ} (f : Z.trace=0) (g : Z*Z=1)
    (e : jordan P' H = (2 * (a:ℂ)) • (1:Pair) - (2 * (b:ℂ)) • Z) :
    (jordan P' H * 1).trace.re / 8 = a ∧ -( (jordan P' H * Z).trace.re / 8 ) = b := by
  rw [Matrix.mul_one,e,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,g]
  simp [trace_sub,trace_smul,trace_one,f]
  constructor <;> ring

theorem value (h : within p q H) (fp : p ⬝ᵥ p=1) (fq : q ⬝ᵥ q=1)
    (a : p ⬝ᵥ n=0) (b : q ⬝ᵥ m=0) :
    jordan (tensor n m) H = (2 * (dotB H m n:ℂ)) • (1:Pair) -
      (2 * (kappa H (tensor p q) m n:ℂ)) • tensor p q := by
  obtain ⟨u,v,e⟩ := h n m a b
  obtain ⟨r,s⟩ := read_coeff (tensor_tr p q) (tensor_sq fp fq)
    (P':=tensor n m) (H:=H) e
  rw [show dotB H m n = u from r,show kappa H (tensor p q) m n = v from s]
  exact e

end SU8.OutputBoundary
