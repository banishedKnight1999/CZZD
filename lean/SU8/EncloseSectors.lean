import SU8.SixthProduct

/-! Absorb the four local factors of the congruence into the
first and last frames of the three-layer circuit. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalSectors
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U V W X Y F₀ F₁ : Single} {p q t r k u v : Circle}
def enclose (g : Tail) (a b c d : Single) : Tail :=
  { g with F := a * g.F, U := b * g.U, X₀ := g.X₀ * c, X₁ := g.X₁ * d }

theorem enclose_ok {g : Tail} (h : g.Valid) (ha : U ∈ SU B) (hb : V ∈ SU B)
    (hc : X ∈ SU B) (hd : Y ∈ SU B) : (enclose g U V X Y).Valid :=
  ⟨su_mul ha h.F,su_mul hb h.U,h.V,h.W,su_mul h.X₀ hc,su_mul h.X₁ hd⟩

theorem enclose_eq (g : Tail) (a b c d : Single) :
    back (a ⊗ₖ b) * g.eval * back (c ⊗ₖ d) = (enclose g a b c d).eval := by
  change tensor 1 a b * _ * tensor 1 c d = _
  simp only [Tail.eval,← Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul]
  rfl

open SU8.OutputSplit
def computedTail (d : Samples) :=
  enclose (tailOf (block d) (deltaL d)) (C₀ d) (C₁ d) (D₀' d) (D₁ d)

theorem computedTail_ok (d : Samples) : (computedTail d).Valid :=
  enclose_ok (tail_exact (block_ok d) (deltaL d)).1 (C₀_ok d) (C₁_ok d) (D₀_ok d) (D₁_ok d)

theorem computedTail_eq (d : Samples) :
    ctrl (OutputBoundary.positive d) (OutputBoundary.negative d) = (computedTail d).eval := by
  rw [positive_eq,negative_eq,← ctrl_mul,← ctrl_mul,← back_ctrl,← back_ctrl,
    (tail_exact (block_ok d) (deltaL d)).2,leftEnd,rightEnd,enclose_eq]
  rfl

end SU8.FinalSectors
