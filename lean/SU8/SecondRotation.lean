import SU8.MatchedAxis

/-! Split the intertwining rotation equally between the two
sectors. The remaining Z phase forces the relative trace to vanish. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
def splitAngle (q : Single) := sqrtPhase (PauliVector.phase q)
def residualGate (q Y : Single) := cov (rotZ (splitAngle q)) (cov (axes q 0) Y)
def firstAngle (q Y : Single) := tracePhase (residualGate q Y)
def secondAngle (w : Circle) := sqrtPhase (flip w)
def rotation (q Y : Single) := sandwichZ (firstAngle q Y) (residualGate q Y)

variable {X Y q : Single} {w : Circle}

theorem split_eq (h : q ∈ SU B) :
    cov (axes q 0) q = rotZ (splitAngle q) * rotZ (splitAngle q) := by
  rw [axes_rotation h,rotZ_mul]
  exact congrArg rotZ (Subtype.ext (sqrtPhase_square _).symm)

theorem residual_special (h : Y ∈ SU B) (q : Single) : residualGate q Y ∈ SU B :=
  su_cov (zu _) (su_cov (axes_special q 0) h)

theorem rotation_ok (h : Y ∈ SU B) (q : Single) :
    rotation q Y ∈ SU B ∧ trace (rotation q Y) = 0 :=
  ⟨sandwich_special (residual_special h q) _,zero_trace (diag_bar (residual_special h q))⟩

theorem split_action (w : Circle) (h : q ∈ SU B) (e : q*X=Y*q) :
    let A := axes q 0
    let c := splitAngle q
    zz2 c * (Aᴴ ⊗ₖ (1:Single)) * RightLayers.sectors (w.val • X) (conj w.val • Y) *
      (A ⊗ₖ (1:Single)) * (zz2 c)ᴴ = residualGate q Y ⊗ₖ rotZ w :=
  RightLayers.turn w (half_turn (axes_special q 0) (split_eq h) e)

theorem phase_action (q Y : Single) (w : Circle) :
    let a := firstAngle q Y
    let b := secondAngle w
    (rotZ a ⊗ₖ rotZ b) * (residualGate q Y ⊗ₖ rotZ w) * (rotZ a ⊗ₖ rotZ b) =
      rotation q Y ⊗ₖ (1:Single) := by
  let b := secondAngle w
  have s : rotZ w = (rotZ b)ᴴ * (rotZ b)ᴴ := inverse_square w
  dsimp only
  rw [← mul_kronecker_mul,← mul_kronecker_mul,s,← Matrix.mul_assoc (rotZ b),
    (z_unit b).right,Matrix.one_mul,show (rotZ b)ᴴ*rotZ b=1 from z_unit b]
  rfl

end SU8.GateRun
