import SU8.OutputPair

/-! Halve the phase about the original axis. On scalar inputs
use the first projected axis in the XZ plane, with angles zero and π/2. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U H : Single} {z : Circle}
def iPhase : Circle := ⟨Complex.I,Complex.norm_I⟩
def halfPhase (U : Single) :=
  if U=1 then oneC else if U= -1 then iPhase else sqrtPhase (phase U)

def around (U : Single) (z : Circle) := turn z.val.re z.val.im (along U pauliY)
def root (U : Single) := around U (halfPhase U)

theorem halfPhase_ok (h : U ∈ SU B) : times (halfPhase U) (halfPhase U) = phase U := by
  apply Subtype.ext
  change (halfPhase U).val * (halfPhase U).val = (phase U).val
  unfold halfPhase
  split
  · rename_i e
    rw [phase_eq h,e]
    simp [oneC,cosine,PauliVector.sine,len,spinVec,dotProduct,Fin.sum_univ_three,Matrix.one_apply]
  split
  · rename_i e
    rw [phase_eq h,e]
    simp [iPhase,cosine,PauliVector.sine,len,spinVec,dotProduct,Fin.sum_univ_three,Matrix.one_apply]
  exact sqrtPhase_square _

theorem around_eq (U : Single) (z : Circle) :
    around U z = axes U pauliY * rotZ z * (axes U pauliY)ᴴ := by
  have e := (uu (axes_special U pauliY)).right
  have f : axes U pauliY * pauliZ * (axes U pauliY)ᴴ = along U pauliY := by
    have b := along_axis U pauliY
    exact (free_eq b.1.1 (axis_un b) b.1.2).symm
  rw [← diagonal_turn,around,RightTilt.turn,RightTilt.turn,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,e,f]

theorem root_unit (U : Single) : root U ∈ SU B := by
  rw [root,around_eq]
  exact su_mul (su_mul (axes_special _ _) (zu _)) (adj (axes_special _ _))

theorem root_sq (h : U ∈ SU B) : root U * root U = U := by
  have e : (axes U pauliY)ᴴ * axes U pauliY = 1 := uu (axes_special _ _)
  rw [root,around_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (axes U pauliY)ᴴ,e,Matrix.one_mul,
    ← Matrix.mul_assoc (rotZ (halfPhase U)),rotZ_mul,halfPhase_ok h,
    ← axes_rotation h pauliY,← Matrix.mul_assoc]
  have k := uncov (uu (axes_special U pauliY)) U
  rw [cov,conjTranspose_conjTranspose] at k
  exact k

theorem halfPhase_cost {x : Samples → Single} (h : Ok live x) :
    Ok live (fun d => halfPhase (x d)) :=
  Ok.branch (h.eq (Ok.one live Single)) (Ok.oneC live)
    (Ok.branch (h.eq (Ok.one live Single).neg) (Ok.subtype (Ok.I live))
      (Ok.sqrtPhase (selectable problem8) (phase_cost h)))

theorem root_cost {x : Samples → Single} (h : Ok live x) :
    Ok live (fun d => root (x d)) := by
  have p := axes_cost h (GateRun.pauliY_cost live)
  exact ((p.mul (halfPhase_cost h).rotZ).mul p.adj).congr fun d => (around_eq _ _).symm

end SU8.OutputSplit
