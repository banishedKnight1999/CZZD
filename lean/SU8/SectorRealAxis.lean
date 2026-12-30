import SU8.SectorSymmetry
import SU8.SymmetricAxis

/-! Diagonalization of a symmetric relative rotation using its
nonzero Pauli vector. A scalar leaves the real basis free. -/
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
def localAngle (U : Single) := ControlledBasis.realAngle (normalized (spinVec U))
def readZ (r : Circle) (U : Single) := argument (cov (y r) U 0 0)

theorem local_diag (a : U ∈ SU B) (b : Uᵀ=U) (t : spinVec U ≠ 0) :
    cov (y (localAngle U)) U = rotZ (PauliVector.phase U) := by
  have d : along U pauliY = y (localAngle U) * pauliZ * (y (localAngle U))ᴴ := by
    have s := OutputSplit.axis_horizontal a b
    rw [PauliVector.direction,if_neg t] at s
    rw [along,PauliVector.direction,if_neg t]
    exact ControlledBasis.realAngle_ok (normalized_unit t) s
  have g : (y (localAngle U))ᴴ * y (localAngle U) = 1 := un_of_su (y_su _)
  have e : cov (y (localAngle U)) U = RightTilt.turn (cosine U) (sine U) pauliZ := by
    apply (congrArg (cov (y (localAngle U))) (turn_eq a pauliY)).trans
    simp only [cov,d,RightTilt.turn,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,g]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g,Matrix.one_mul,
      Matrix.mul_assoc,g,Matrix.mul_one]
  rw [e,← diagonal_turn,PauliVector.phase_eq a]
  simp

theorem nonscalar (a : U ∈ SU B) (t : spinVec U ≠ 0) :
    (PauliVector.phase U).val ≠ conj (PauliVector.phase U).val := by
  intro h
  have e := congrArg Complex.im h
  simp [PauliVector.phase_eq a,PauliVector.sine] at e
  linarith [len_pos t]

theorem readZ_diag (h : ∃ z, cov (y r) U = rotZ z) :
    cov (y r) U = rotZ (readZ r U) := by
  obtain ⟨z,hz⟩ := h
  have h : argument z.val = z := by
    apply Subtype.ext
    simpa only [z.property,Complex.ofReal_one,mul_one] using recover_argument z.val
  simp [readZ,hz,rotZ,pick,h]

theorem scalar_diag (a : U ∈ SU B) (t : spinVec U = 0) (r : Circle) :
    cov (y r) U = rotZ (readZ r U) := by
  apply readZ_diag
  apply z_of_zero (su_mul (su_mul (su_adj (y_su r)) a) (y_su r))
  rw [scalar_matrix a t,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show (y r)ᴴ * y r = 1 from un_of_su (y_su r)]
  simp

end SU8.FinalSectors
