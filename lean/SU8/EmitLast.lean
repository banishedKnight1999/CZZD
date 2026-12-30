import SU8.ProgramFields

/-! Emit the native slots of steps six through eight. The output
phase also absorbs the fixed phase of the middle template. -/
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
open SU8.FinalSectors
variable {g : Tail}

def fillLeft (h : g.Valid) (α β : Circle) :=
  left_params (extract g.F h.F) (extract g.U h.U) (extract g.V h.V) (extract g.W h.W)
    α (Reconstruct.times β g.u) g.w g.b g.c g.d g.f g.h g.k g.v g.a

theorem fillLeft_ok (h : g.Valid) (α β : Circle) :
    leftChunk (fillLeft h α β) * back (localPair (extract g.X₀ h.X₀) (extract g.X₁ h.X₁)) =
      front (frame (rotY α)) * front (rotZ β) * g.eval := by
  rw [left_expansion,Tail.eval]
  simp only [← Matrix.mul_assoc,front_mul,front_tensor]
  rw [Matrix.mul_assoc (frame (rotY α)) (rotZ β),rotZ_mul]
  change tensor (frame (rotY α) * rotZ (Reconstruct.times β g.u))
      (frame (extract g.F h.F)) (frame (extract g.U h.U)) *
      slab g.w g.v g.a * tensor 1 (frame (extract g.V h.V)) (y g.h) *
      slab oneC g.b g.c * tensor 1 (frame (extract g.W h.W)) (y g.k) *
      slab quarter g.d g.f * back (localPair (extract g.X₀ h.X₀) (extract g.X₁ h.X₁)) = _
  rw [localPair,extract_frame,extract_frame,extract_frame,extract_frame,extract_frame,extract_frame]
  rfl

def leftTable (d : Samples) (p : Circle) :=
  fillLeft (computedTail_ok d) (finalY d) (Reconstruct.times p (Reconstruct.flip imaginary))

def leftX (d : Samples) := extract (computedTail d).X₀ (computedTail_ok d).X₀
def leftY (d : Samples) := extract (computedTail d).X₁ (computedTail_ok d).X₁

open SU8.OutputBoundary (positive negative)
theorem leftFinish (p w : Circle) {A B : Pair} (h : g.Valid) (e : ctrl A B = g.eval) :
    leftChunk (fillLeft h w (Reconstruct.times p (Reconstruct.flip imaginary))) *
      back (localPair (extract g.X₀ h.X₀) (extract g.X₁ h.X₁)) * front (rotZ imaginary) =
      front (frame (rotY w)) * front (rotZ p) * ctrl A B := by
  have comm : ctrl A B * front (rotZ imaginary) = front (rotZ imaginary) * ctrl A B :=
    (z_ctrl imaginary A B).2.trans (z_ctrl imaginary A B).1.symm
  rw [fillLeft_ok,← e,Matrix.mul_assoc _ (ctrl _ _),comm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (front (rotZ _)) (front (rotZ imaginary)),
    front_mul,← rotZ_mul,Matrix.mul_assoc (rotZ p),rotZ_inverse,Matrix.mul_one]

theorem leftTable_exact (d : Samples) (p : Circle) :
    leftChunk (leftTable d p) * back (localPair (leftX d) (leftY d)) * front (rotZ imaginary) =
      front (frame (rotY (finalY d))) * front (rotZ p) * ctrl (positive d) (negative d) :=
  leftFinish p (finalY d) (computedTail_ok d) (computedTail_eq d)

end SU8.Emission
