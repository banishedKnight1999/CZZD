import SU8.TiltPhase

/-! Use the forward relative axis and the negative sine in the
inverse rotation. A scalar input uses the first perpendicular vector. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.AdjustInput
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.RightPlane
variable {Q r : Single}
def moved (Q r : Single) := along (baseRot Q r) r
def before (Q r : Single) := cov (rotZ (offset Q r))ᴴ (moved Q r)

theorem moved_orthogonal (q : Q ∈ SU B) (v : Vec r) : trace (r * moved Q r) = 0 := by
  rw [trace_mul_comm]
  exact orthogonal (baseRot_special q _) v (baseRot_trace v _)

theorem before_axis (Q r : Single) : Axis (before Q r) :=
  axis_cov (z_unit _).adj (along_axis _ _)

theorem moved_frame (Q r : Single) : cov (rotZ (offset Q r)) (before Q r) = moved Q r := by
  simpa [before] using uncov (z_unit (offset Q r)).adj (moved Q r)

theorem adjusted_turn (q : Q ∈ SU B) (r : Single) :
    let e := baseRot Q r
    let t := offset Q r
    rotZ t * Qᴴ * rotZ t = RightTilt.turn (cosine e) (-(sine e)) (before Q r) := by
  let t := offset Q r
  let e := baseRot Q r
  have b : Qᴴ * (rotZ t * rotZ t) = RightTilt.turn (cosine e) (-(sine e)) (moved Q r) := by
    have h := congrArg Matrix.conjTranspose (turn_eq (baseRot_special q r) r)
    rw [turn_adj (along_axis _ _).1.1] at h
    rw [show Qᴴ * (rotZ t * rotZ t) = (baseRot Q r)ᴴ from (conjTranspose_conjTranspose _).symm]
    exact h
  have u := z_unit t
  change rotZ t * Qᴴ * rotZ t =
    RightTilt.turn (cosine e) (-(sine e)) (cov (rotZ t)ᴴ (moved Q r))
  rw [← RightTilt.cov_turn u.adj,← b,cov,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc,u.right,Matrix.mul_one]

theorem before_angle (q : Q ∈ SU B) (r : Single) :
    cosine (baseRot Q r) ^ 2 + (-(sine (baseRot Q r))) ^ 2 = 1 := by
  rw [neg_sq];exact unit_angle (baseRot_special q r)

end SU8.AdjustInput
