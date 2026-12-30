import SU8.SecondGateCosts

/-! Choose the last free angle on the second layer by one
homogeneous linear equation on its doubled phase. -/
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
def phaseFor (A : Single) := double (-A.trace.im) (-(trace (A * pauliZ)).re)

theorem phaseFor_ok (A : Single) :
    (trace (A * (rotZ (phaseFor A) * rotZ (phaseFor A)))).im = 0 := by
  let t := phaseFor A
  have h : (-A.trace.im) * (t.val*t.val).re + (-(trace (A * pauliZ)).re) * (t.val*t.val).im = 0 :=
    double_zero _ _
  rw [rotZ_mul,RightTilt.z_formula,RightTilt.turn,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,trace_smul]
  simp [Reconstruct.times,← show t=phaseFor A from rfl]
  simp at h
  linarith

def offset (Q r : Single) := phaseFor (r * Qᴴ)
def baseRot (Q r : Single) :=
  let t := offset Q r
  (Qᴴ * (rotZ t * rotZ t))ᴴ

theorem baseRot_special (q : Q ∈ SU B) (r : Single) : baseRot Q r ∈ SU B :=
  adj (Sectors.su_mul (adj q) (Sectors.su_mul (zu _) (zu _)))

theorem baseRot_trace (v : Vec r) (Q : Single) : (trace (baseRot Q r * r)).im = 0 := by
  have h := phaseFor_ok (r*Qᴴ)
  rw [Matrix.mul_assoc] at h
  have b := trace_conjTranspose (r * (Qᴴ * (rotZ (offset Q r) * rotZ (offset Q r))))
  rw [conjTranspose_mul,v.1,Complex.star_def] at b
  rw [baseRot,b,Complex.conj_im,offset,h,neg_zero]

theorem turn_adj {b : Single} (h : bᴴ=b) (x y : ℝ) :
    (RightTilt.turn x y b)ᴴ = RightTilt.turn x (-y) b := by
  simp [RightTilt.turn,conjTranspose_smul,Complex.star_def,h]

end SU8.AdjustInput
