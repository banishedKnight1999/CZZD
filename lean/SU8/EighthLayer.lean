import SU8.SectorRealAxis

/-! Use the first nonzero rotation vector. If neither rotation
fixes an axis, return to the original Z frame. -/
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
theorem commuting_diag (a : U ∈ SU B) (b : Uᵀ=U) (t : spinVec U ≠ 0)
    (c : V ∈ SU B) (d : U * V = V * U) :
    let r := localAngle U
    cov (y r) U = rotZ (readZ r U) ∧ cov (y r) V = rotZ (readZ r V) := by
  let r := localAngle U
  have e := local_diag a b t
  refine ⟨readZ_diag ⟨_,e⟩,readZ_diag ?_⟩
  let W := cov (y r) V
  have hW : W ∈ SU B := su_mul (su_mul (su_adj (y_su r)) c) (y_su r)
  have h' : rotZ (PauliVector.phase U) * W = W * rotZ (PauliVector.phase U) := by
    rw [← e]
    change cov (y r) U * cov (y r) V = cov (y r) V * cov (y r) U
    rw [← cov_mul (un_of_su (y_su r)),← cov_mul (un_of_su (y_su r)),d]
  have h0 := congrArg (fun Z : Single => Z 0 1) h'
  simp [rotZ,mul_diagonal,diagonal_mul,pick] at h0
  have hz : ((PauliVector.phase U).val - conj (PauliVector.phase U).val) * W 0 1 = 0 := by
    rw [sub_mul,h0,mul_comm,sub_self]
  exact z_of_zero hW ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (nonscalar a t)))

def eighth (s : Circle) (U V : Single) :=
  if spinVec U = 0 then
    if spinVec V = 0 then Reconstruct.flip s else localAngle V
  else localAngle U

theorem eighth_ok (s : Circle) (a : U ∈ SU B) (b : Uᵀ=U)
    (c : V ∈ SU B) (f : Vᵀ=V) (d : U * V = V * U) :
    let r := eighth s U V
    cov (y r) U = rotZ (readZ r U) ∧ cov (y r) V = rotZ (readZ r V) := by
  unfold eighth
  split
  · rename_i h
    split
    · exact ⟨scalar_diag a h _,scalar_diag c (by assumption) _⟩
    exact (commuting_diag c f (by assumption) a d.symm).symm
  exact commuting_diag a b (by assumption) c d

end SU8.FinalSectors
