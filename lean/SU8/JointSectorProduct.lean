import SU8.JointSectorRead
import SU8.SectorPhaseProof

/-! Splitting both relative angles yields opposite signs in
the two sectors of each control qubit. -/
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
theorem four_parts (s : Circle) (a : U ∈ SU B) (b : V ∈ SU B) :
    let x := beta U V
    let t := correction U V
    let r := jointAngle s U V
    let u := halfB s U V
    let v := halfC s U V
    let F := output3 s U V
    F ∈ SU B ∧
    U * rotZ x * rotZ t * y r = F * (rotZ v)ᴴ * (rotZ u)ᴴ ∧
    V * rotZ x * (rotZ t)ᴴ * y r = F * (rotZ v)ᴴ * rotZ u ∧
    bar V * (rotZ x)ᴴ * rotZ t * y r = F * rotZ v * (rotZ u)ᴴ ∧
    bar U * (rotZ x)ᴴ * (rotZ t)ᴴ * y r = F * rotZ v * rotZ u := by
  have h := aligned a b
  obtain ⟨rb,rc,rd⟩ := read_sectors s h
  obtain ⟨F,rfl,h₀,h₁,h₂,h₃⟩ := outer_pair (start s U V) (halfB s U V) (halfC s U V)
  unfold halfB halfC at h₁ h₂ h₃
  rw [half_ok] at h₁ h₂
  rw [half_ok,half_ok] at h₃
  refine ⟨su_mul (su_mul (su_mul h.first (y_su _)) (su_z _)) (su_z _),
    h₀.symm,rb.trans h₁.symm,?_,?_⟩
  · simpa only [n2,right,bar_mul,bar_z,halfB,halfC] using rc.trans h₂.symm
  simpa only [n0,left,bar_mul,bar_z,halfB,halfC] using rd.trans h₃.symm

theorem outer_exact (s e : Circle) (a : Un U) (b : Un V) :
    let A := special U
    let B' := special V
    let p := detPhase U
    let q := detPhase V
    quad U V e * dual oneC (beta A B') * back (zz2 (correction A B')) *
      tensor 1 1 (y (jointAngle s A B')) =
      tensor (rotZ (alpha p q)) (rotZ (sigma8 p q e)) (output3 s A B') *
        slab (gamma p q e) (Reconstruct.flip (halfC s A B')) (Reconstruct.flip (halfB s A B')) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := phases (detPhase U) (detPhase V) e
  obtain ⟨_,hr₀,hr₁,hr₂,hr₃⟩ := four_parts s (special_unit a) (special_unit b)
  dsimp only
  rw [outer_quad,h₀,h₁,h₂,h₃,← hr₀,← hr₁,← hr₂,← hr₃,quad,dual0,
    show tensor 1 1 (y (jointAngle s (special U) (special V))) =
      back ((1:Single) ⊗ₖ y (jointAngle s (special U) (special V))) from rfl]
  conv_lhs =>
    lhs;lhs;lhs
    rw [special_eq U,special_eq V,bar_scale,bar_scale]
  simp only [back_ctrl,blk_back,blk_zz,ctrl_mul,blk_mul,Matrix.smul_mul,smul_smul]

end SU8.FinalSectors
