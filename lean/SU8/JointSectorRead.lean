import SU8.EighthLayer

/-! Read the two relative angles in the common eighth frame.
The fourth sector follows from the product identity. -/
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
def jointAngle (s : Circle) (U V : Single) := eighth s (relB U V) (relC U V)
def zB (s : Circle) (U V : Single) := readZ (jointAngle s U V) (relB U V)
def zC (s : Circle) (U V : Single) := readZ (jointAngle s U V) (relC U V)
def start (s : Circle) (U V : Single) := n0 U V * y (jointAngle s U V)

theorem read_sectors (s : Circle) (h : Joint U V) :
    let r := jointAngle s U V
    let T := start s U V
    n1 U V * y r = T * rotZ (zB s U V) ∧
    n2 U V * y r = T * rotZ (zC s U V) ∧
    bar (n0 U V) * y r = T * rotZ (zC s U V) * rotZ (zB s U V) := by
  let r := jointAngle s U V
  have g := eighth_ok s h.b h.sb h.c h.sc h.commute
  have clear (X Y : Single) (z : Circle) (e : cov (y r) X = rotZ z) :
      Y * X * y r = Y * y r * rotZ z := by
    rw [← e,cov,Matrix.mul_assoc Y (y r),← Matrix.mul_assoc (y r),
      ← Matrix.mul_assoc (y r),(un_of_su (y_su r)).right,Matrix.one_mul,Matrix.mul_assoc]
  have b := clear _ (n0 U V) _ g.1
  have c := clear _ (n0 U V) _ g.2
  unfold relB at b
  unfold relC at c
  rw [← Matrix.mul_assoc (n0 U V) (n0 U V)ᴴ,(un_of_su h.first).right,Matrix.one_mul] at b c
  refine ⟨b,c,?_⟩
  change bar (n0 U V) * y r = n0 U V * y r * rotZ (zC s U V) * rotZ (zB s U V)
  rw [← h.last,clear _ (n2 U V) _ g.1,c]
  rfl

def halfB (s : Circle) (U V : Single) := sqrtPhase (zB s U V)
def halfC (s : Circle) (U V : Single) := sqrtPhase (zC s U V)
def output3 (s : Circle) (U V : Single) :=
  start s U V * rotZ (halfC s U V) * rotZ (halfB s U V)

theorem half_ok (z : Circle) : rotZ (sqrtPhase z) * rotZ (sqrtPhase z) = rotZ z := by
  rw [rotZ_mul,show times (sqrtPhase z) (sqrtPhase z) = z from Subtype.ext (sqrtPhase_square _)]

end SU8.FinalSectors
