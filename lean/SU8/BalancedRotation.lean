import SU8.RemoveCorrelation
import SU8.SeventhEdgeSplit

/-! Transport the relative rotation through the negative
branch and split it at the computed half angle. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
open SU8.LastBlock (f_mul f_adj f_su)
variable {W : Pair} {c s : ℝ}
def fullAngle (c s : ℝ) := argument ((c:ℂ)+(s:ℂ)*Complex.I)
def halfAngle (c s : ℝ) := sqrtPhase (fullAngle c s)
def inFrame (L : Single) (x : Circle) := L * rotZ x * Lᴴ

theorem inFrame_unit (u : U ∈ SU B) (x : Circle) :
    inFrame U x ∈ SU B := Sectors.su_mul (Sectors.su_mul u (su_z _)) (su_adj u)

theorem half_angle_ok (h : c^2+s^2=1) (a : Axis A) :
    let r := inFrame (freeBasis A) (halfAngle c s)
    r * r = RightTilt.turn c s A := by
  let L := freeBasis A
  have u := un_of_su (free_su A)
  have e : (fullAngle c s).val = (c:ℂ)+(s:ℂ)*Complex.I := by
    simpa only [realCircle c s h,Complex.ofReal_one,mul_one] using
      recover_argument ((c:ℂ)+(s:ℂ)*Complex.I)
  have k : rotZ (fullAngle c s) = RightTilt.turn c s pauliZ := by
    rw [RightTilt.z_formula,e];simp
  have m := RightTilt.cov_turn u.adj c s pauliZ
  rw [cov,cov,conjTranspose_conjTranspose,← free_eq a.1.1 (axis_un a) a.1.2] at m
  dsimp only [inFrame,halfAngle]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (freeBasis A)ᴴ (freeBasis A),
    show Lᴴ * L = 1 from u,Matrix.mul_one,Matrix.mul_assoc L,FinalSectors.half_ok,k,m]

theorem transport_turn (h : Un W) (e : W * LastBlock.first H * Wᴴ = LastBlock.first A)
    (c s : ℝ) :
    W * LastBlock.first (RightTilt.turn c s H) = LastBlock.first (RightTilt.turn c s A) * W := by
  have t : W * LastBlock.first H = LastBlock.first A * W := by
    rw [← e,Matrix.mul_assoc _ Wᴴ W,show Wᴴ * W = 1 from h,Matrix.mul_one]
  unfold LastBlock.first at t ⊢
  simp only [RightTilt.turn,add_kronecker,smul_kronecker,one_kronecker_one,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,t]

theorem inverse_frame (u : Un U) (x : Circle) :
    inFrame U (Reconstruct.flip x) * inFrame U x = 1 := by
  rw [inFrame,inFrame,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,
    show Uᴴ * U = 1 from u,Matrix.mul_one,Matrix.mul_assoc U,rotZ_inverse,Matrix.mul_one,u.right]

theorem first_one : LastBlock.first 1 = 1 := one_kronecker_one

theorem inFrame_comm (u : Un U) (x : Circle) :
    inFrame U x * (U * pauliZ * Uᴴ) = U * pauliZ * Uᴴ * inFrame U x := by
  have a : rotZ x * pauliZ = pauliZ * rotZ x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotZ,pauliZ,diagonal_mul,mul_diagonal]
  simp only [inFrame,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,show Uᴴ * U = 1 from u,
    Matrix.mul_one]
  rw [Matrix.mul_assoc U (rotZ x),a,← Matrix.mul_assoc]

end SU8.ThirdLayer
