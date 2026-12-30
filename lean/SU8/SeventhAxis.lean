import SU8.SingleCorrelation
import SU8.ObservableAxis

/-! Rotate the extracted direction about the sixth axis. Its
Y component gives one linear equation in the doubled phase. The signed
pitch of the resulting real axis is the rotation between layers. -/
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
def body (m : Circle) (v : V 3) := cov (y m) (mat v)
def rho (m : Circle) (v : V 3) :=
  let q := vec (body m v)
  GateRun.double (q 1) (q 0)
def nextAxis (m : Circle) (v : V 3) := cov (rotZ (rho m v)) (body m v)
def seventh (m : Circle) (v : V 3) := pitch oneC (nextAxis m v)

theorem cleared (m : Circle) (v : V 3) : vec (nextAxis m v) 1 = 0 := by
  let q := body m v 0 1
  let t := rho m v
  have e : -q.im * (t.val*t.val).re + q.re * (t.val*t.val).im = 0 :=
    GateRun.double_zero (-q.im) q.re
  have a : nextAxis m v 0 1 = conj (t.val*t.val)*q := by
    simp [nextAxis,cov,t,q,rotZ,z_adjoint,pick,Reconstruct.flip,diagonal_apply,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def]
    ring
  change -(nextAxis m v 0 1).im = 0
  rw [a,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linarith

theorem next_eq (m : Circle) (h : v ⬝ᵥ v=1) :
    nextAxis m v = y (seventh m v) * pauliZ * (y (seventh m v))ᴴ := by
  have b : Axis (nextAxis m v) :=
    axis_cov (z_unit _) (axis_cov (uu (y_su _)) (unit_mat h))
  have k := realAngle_ok (mat_axis b) (cleared m v)
  rw [realAngle,vec_eq b.1] at k
  exact k

theorem axis_restored (m : Circle) (h : v ⬝ᵥ v=1) :
    mat v = (y m * basis (rho m v) (seventh m v)) * pauliZ *
      (y m * basis (rho m v) (seventh m v))ᴴ := by
  let a := y m * rotZ (rho m v)
  have u := (uu (y_su m)).mul (z_unit (rho m v))
  have e : aᴴ * mat v * a = nextAxis m v := by
    simp only [a,nextAxis,body,cov,conjTranspose_mul,Matrix.mul_assoc]
  have q : mat v = a * nextAxis m v * aᴴ := by
    rw [← e]
    simpa only [cov,conjTranspose_conjTranspose] using (uncov u (mat v)).symm
  rw [q,next_eq m h]
  simp only [a,basis,y,conjTranspose_mul,Matrix.mul_assoc]

end SU8.ControlledBasis
