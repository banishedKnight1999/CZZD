import SU8.ProgramFields
import SU8.RightEmit

/-! Emit the first three layers and incorporate the input-side
phase of the middle program into the first gate. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
open SU8.RightLayers (Layer)
def fillRight (l m n : Layer) (v : Full) :=
  right_params l m n (extract l.a l.ha) (extract l.b l.hb) (extract m.a m.ha) (extract m.b m.hb)
    (extract n.a n.ha) (extract n.b n.hb) v

theorem fillRight_ok (l m n : Layer) (h : n.y=oneC) (v : Full) :
    rightChunk (fillRight l m n v) =
      ctrl (n.pos*m.pos*l.pos) (n.neg*m.neg*l.neg) * front (frame v) := by
  rw [right_expansion]
  change slab n.x oneC n.z * back (frame (extract n.a n.ha) ⊗ₖ frame (extract n.b n.hb)) *
      (slab m.x m.y m.z * back (frame (extract m.a m.ha) ⊗ₖ frame (extract m.b m.hb))) *
      (slab l.x l.y l.z * back (frame (extract l.a l.ha) ⊗ₖ frame (extract l.b l.hb))) *
      front (frame v) = _
  simp only [extract_frame]
  rw [← h,layer_ctrl,layer_ctrl,layer_ctrl,ctrl_mul,ctrl_mul]

def firstFrame (q : Circle) (v : Full) :=
  extract (rotZ (Reconstruct.flip quarter) * rotZ q * frame v)
    (su_mul (su_mul (su_z _) (su_z q)) (su_frame v))

theorem rightFinish (l m n : Layer) (h : n.y = oneC) {X Y : Single}
    (hx : X ∈ SU B) (hy : Y ∈ SU B) (q : Circle) (v : Full) :
    front (rotZ quarter) * back (localPair (extract X hx) (extract Y hy)) *
      rightChunk (fillRight l m n (firstFrame q v)) =
      ctrl ((X ⊗ₖ Y) * n.pos * m.pos * l.pos) ((X ⊗ₖ Y) * n.neg * m.neg * l.neg) *
        front (rotZ q) * front (frame v) := by
  let C := (frame (extract X hx) ⊗ₖ frame (extract Y hy)) * (n.pos*m.pos*l.pos)
  let D := (frame (extract X hx) ⊗ₖ frame (extract Y hy)) * (n.neg*m.neg*l.neg)
  have he := (z_ctrl quarter C D).1.trans (z_ctrl quarter C D).2.symm
  rw [fillRight_ok _ _ _ h,firstFrame,extract_frame,Matrix.mul_assoc,← Matrix.mul_assoc (back _),back_ctrl,localPair,ctrl_mul,
    ← Matrix.mul_assoc,he,Matrix.mul_assoc _ (front (rotZ quarter)),front_mul,
    ← Matrix.mul_assoc (rotZ quarter),← Matrix.mul_assoc (rotZ quarter),
    rotZ_cancel,Matrix.one_mul,← front_mul]
  simp only [C,D,extract_frame,Matrix.mul_assoc]

end SU8.Emission
