import SU8.OrientedDirections

/-! Fix the frame on the first spectator by sending Z and X to
the two chosen directions. The remaining Z rotation is fixed by its
ordered phase square root. -/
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
def preferred (x : V 3) := freeBasis (mat x)
def side (x u : V 3) := cov (preferred x) (mat u)
def azimuth (x u : V 3) := sqrtPhase (argument (side x u 0 1))
def frameZX (x u : V 3) := preferred x * rotZ (azimuth x u)

theorem preferred_ok (x : V 3) : preferred x ∈ SU B := free_su _
theorem frameZX_ok (x u : V 3) : frameZX x u ∈ SU B :=
  su_mul (preferred_ok x) (zu _)

theorem mapsZ (h : x ⬝ᵥ x=1) (u : V 3) : frameZX x u * pauliZ * (frameZX x u)ᴴ = mat x := by
  have b := unit_mat h
  rw [frameZX,free_z]
  exact (free_eq b.1.1 (axis_un b) b.1.2).symm

theorem xy_unit {z : ℂ} (h : Axis (xy z)) : ‖z‖=1 := by
  have e := h.2
  simp [xy,det_fin_two] at e
  have g : Complex.normSq z = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self,mul_comm,Complex.ofReal_one]
    exact e
  rw [← Complex.sq_norm] at g
  nlinarith [norm_nonneg z]

theorem mapsX (h : x ⬝ᵥ x=1) (b : u ⬝ᵥ u=1) (t : x ⬝ᵥ u=0) :
    frameZX x u * mat (std 0) * (frameZX x u)ᴴ = mat u := by
  have a := uu (preferred_ok x)
  have g : Axis (side x u) := axis_cov a (unit_mat b)
  have z : cov (preferred x) (mat x) = pauliZ := by
    have d := unit_mat h
    exact free_diag d.1.1 (axis_un d) d.1.2
  have p : trace (pauliZ * side x u) = 0 := by
    rw [← z,side,orth_cov a,PauliVector.trace_mul,t,Complex.ofReal_zero,mul_zero]
  have f := of_z_orthogonal g.1 p
  have l : ‖side x u 0 1‖=1 := xy_unit (f ▸ g)
  have q : (azimuth x u).val * (azimuth x u).val = side x u 0 1 := by
    rw [azimuth,sqrtPhase_square]
    simpa only [l,Complex.ofReal_one,mul_one] using recover_argument (side x u 0 1)
  have w : rotZ (azimuth x u) * mat (std 0) * (rotZ (azimuth x u))ᴴ = side x u := by
    conv_rhs => rw [f,← q]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal_mul,mul_diagonal,rotZ,pick,xy,mat,sigma,std,OutputBoundary.axis,
        Pi.single_apply,Complex.star_def]
  rw [frameZX,conjTranspose_mul,Matrix.mul_assoc (preferred x),
    Matrix.mul_assoc (preferred x),← Matrix.mul_assoc _ (rotZ (azimuth x u))ᴴ,w]
  simpa only [side,cov,conjTranspose_conjTranspose,Matrix.mul_assoc] using uncov a (mat u)

end SU8.ControlledBasis
