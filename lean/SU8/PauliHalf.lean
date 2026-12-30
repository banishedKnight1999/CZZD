import SU8.PauliAxis

/-! Choose the sign giving the identity in the scalar case.
The inverse square root on the other branch uses phase order. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
variable {x y : V 3} {H U : Single}
def signed (U : Single) : Single := if spinVec U = 0 then 1 else U
def halfTurn (U : Single) := if spinVec U = 0 then oneC else sqrtPhase (flip (phase U))

theorem inverse_square (z : Circle) :
    rotZ z = (rotZ (sqrtPhase (flip z)))ᴴ * (rotZ (sqrtPhase (flip z)))ᴴ := by
  rw [← conjTranspose_mul,rotZ_mul,show times (sqrtPhase (flip z)) (sqrtPhase (flip z))
    = flip z from Subtype.ext (sqrtPhase_square _),← z_adjoint,conjTranspose_conjTranspose]

theorem signed_half (u : U ∈ SU B) (H : Single) :
    cov (axes U H) (signed U) = (rotZ (halfTurn U))ᴴ * (rotZ (halfTurn U))ᴴ := by
  by_cases t : spinVec U = 0
  · rw [signed,if_pos t,halfTurn,if_pos t,rotZ_one,conjTranspose_one,Matrix.one_mul,cov,Matrix.mul_one]
    exact uu (axes_special U H)
  rw [signed,if_neg t,halfTurn,if_neg t,axes_rotation u,inverse_square]

theorem signed_motion (u : U ∈ SU B) {X Y : Single} (e : X*U = U*Y) :
    X * signed U = signed U * Y := by
  rw [signed];split
  · rename_i t
    rcases scalar_sign u t with q|q <;> rw [q] at e <;> simpa using e
  exact e

end SU8.PauliVector
