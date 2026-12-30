import SU8.TransformedSectors

/-! Remove the determinant phase from both blocks by the
ordered square root. The three diagonal angles use the two prescribed
products of sector phases. -/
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
def detPhase (U : Single) := sqrtPhase (argument U.det)
def special (U : Single) := conj (detPhase U).val • U

theorem detPhase_ok (h : Un U) : (detPhase U).val * (detPhase U).val = U.det := by
  have hn : ‖U.det‖ = 1 := by
    have hh := congrArg det (show Uᴴ * U = 1 from h)
    rw [det_mul,det_conjTranspose,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm,det_one] at hh
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa using (Complex.ofReal_injective (hh.trans Complex.ofReal_one.symm))
  rw [detPhase,sqrtPhase_square]
  simpa only [hn,Complex.ofReal_one,mul_one] using recover_argument U.det

theorem special_unit (h : Un U) : special U ∈ SU B := by
  have hc : (detPhase U).val * conj (detPhase U).val = 1 := by rw [mul_comm,conj_unit]
  rw [special,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose,
    conjTranspose_smul,Complex.star_def,starRingEnd_self_apply,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hc,one_smul,det_smul,← detPhase_ok h]
  refine ⟨h,?_⟩
  rw [show Fintype.card B = 2 from Fintype.card_fin _,← pow_two,← mul_pow,conj_unit,one_pow]

theorem special_eq (U : Single) : U = (detPhase U).val • special U := by
  rw [special,smul_smul,mul_comm,conj_unit,one_smul]

def alpha (p q : Circle) := sqrtPhase (times p q)
def sigma8 (p q t : Circle) := sqrtPhase (times p (times (times imaginary t) (Reconstruct.flip q)))
def gamma (p q t : Circle) :=
  times p (Reconstruct.flip (times (alpha p q) (sigma8 p q t)))

theorem alpha_eq (p q : Circle) :
    (alpha p q).val * (alpha p q).val = p.val * q.val := sqrtPhase_square _
theorem sigma_eq (p q t : Circle) :
    (sigma8 p q t).val * (sigma8 p q t).val =
    p.val * (Complex.I * t.val * conj q.val) := sqrtPhase_square _

variable {g : Samples → Single} {a b e : Samples → Circle}
theorem detPhase_cost (h : Ok live g) : Ok live (fun d => detPhase (g d)) :=
  Ok.sqrtPhase (selectable problem8) h.det.argument
theorem special_cost (h : Ok live g) : Ok live (fun d => special (g d)) :=
  h.scale (detPhase_cost h).val.conj

theorem alpha_cost (h : Ok live a) (i : Ok live b) :
    Ok live (fun d => alpha (a d) (b d)) :=
  Ok.sqrtPhase (selectable problem8) (h.timesC i)

theorem sigma_cost (h : Ok live a) (i : Ok live b) (j : Ok live e) :
    Ok live (fun d => sigma8 (a d) (b d) (e d)) := by
  have c : Ok live (fun _ => imaginary) := Ok.subtype (Ok.I live)
  exact Ok.sqrtPhase (selectable problem8) (h.timesC ((c.timesC j).timesC i.flipC))

theorem gamma_cost (h : Ok live a) (i : Ok live b) (j : Ok live e) :
    Ok live (fun d => gamma (a d) (b d) (e d)) :=
  h.timesC ((alpha_cost h i).timesC (sigma_cost h i j)).flipC

end SU8.FinalSectors
