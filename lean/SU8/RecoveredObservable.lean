import SU8.MatchObservable
import SU8.ObservableCosts

/-! Read the directions after returning to the physical basis.
The ordered extraction depends only on the input matrix, including
the case of coincident eigenvalues. -/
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
def fxPair := fx ⊗ₖ (1:Single)
def pre (A : Pair) := fxPairᴴ * A * fxPair
def initial (A : Pair) := (pre A)ᴴ * ZI * pre A
def m6Angle (A : Pair) := sixth (initial A)
def o6 (A : Pair) := omega (initial A)
def change (A : Pair) := fx ⊗ₖ y (m6Angle A)
def recovered (A : Pair) := change A * reduced (initial A) * (change A)ᴴ
def a (A : Pair) := aVec (recovered A)
def c (A : Pair) := cVec (recovered A)
def d (A : Pair) := dVec (recovered A)
def r6 (A : Pair) := rho (m6Angle A) (d A)
def n7 (A : Pair) := seventh (m6Angle A) (d A)
def k7 (A : Pair) := angleK (a A) (c A)
def adjust (A : Pair) := fxᴴ * orient (a A) (c A)
def enter (A : Pair) := pre A * ((1:Single) ⊗ₖ y (m6Angle A)) * zz2 (o6 A)
def leave (A : Pair) := (adjust A ⊗ₖ basis (r6 A) (n7 A)) * sy (k7 A)

theorem fxPair_unit : Un fxPair := tensor_unit (uu su_fx) one_unit
theorem change_unit (A : Pair) : Un (change A) := tensor_unit (uu su_fx) (uu (y_su _))
theorem pre_unit (h : A ∈ SU P) : Un (pre A) :=
  (fxPair_unit.adj.mul (uu h)).mul fxPair_unit

theorem initial_ok (h : A ∈ SU P) : Reflect (initial A) := ZI_reflect.move (pre_unit h)
theorem recovered_ok (h : A ∈ SU P) : SingleTerm (recovered A) (a A) (c A) (d A) := by
  have r := initial_ok h
  obtain ⟨_,_,_,t⟩ := single_product (reduced_ok r) (no_local r)
  exact recover (t.move (uu su_fx) (uu (y_su (m6Angle A))))

theorem adjust_special (A : Pair) : adjust A ∈ SU B :=
  su_mul (adj su_fx) (orient_unit _ _)

theorem enter_unit (h : A ∈ SU P) : Un (enter A) :=
  ((pre_unit h).mul (tensor_unit one_unit (uu (y_su _)))).mul (zz2_unit _)

theorem leave_unit (A : Pair) : Un (leave A) :=
  (tensor_unit (uu (adjust_special _)) (basis_unit _ _)).mul (sy_unit _)

theorem leave_eq (A : Pair) :
    change A * leave A = pairFrame (m6Angle A) (a A) (c A) (d A) * sy (k7 A) := by
  rw [change,leave,← Matrix.mul_assoc,← mul_kronecker_mul,adjust,
    ← Matrix.mul_assoc,(uu su_fx).right,Matrix.one_mul]
  rfl

theorem align (h : A ∈ SU P) :
    (enter A)ᴴ * ZI * enter A = leave A * ZI * (leave A)ᴴ := by
  have t : change A * reduced (initial A) * (change A)ᴴ =
      (change A * leave A) * ZI * (change A * leave A)ᴴ := by
    rw [leave_eq]
    exact matched (recovered_ok h) (m6Angle A)
  have r := congrArg (fun W : Pair => (change A)ᴴ * W * change A) t
  have eq : (enter A)ᴴ * ZI * enter A = reduced (initial A) := by
    rw [enter,grow,grow];rfl
  have u : (change A)ᴴ * change A = 1 := change_unit A
  rw [eq]
  simp only [conjTranspose_mul,Matrix.mul_assoc] at r
  rw [← Matrix.mul_assoc (change A)ᴴ,u,Matrix.one_mul,
    ← Matrix.mul_assoc (change A)ᴴ,u,Matrix.one_mul] at r
  simpa only [Matrix.mul_one,Matrix.mul_assoc] using r

end SU8.ControlledBasis
