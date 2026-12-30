import SU8.GramPhase

/-! The first spectator phase and the controlled phase are
computed from the same pair of Gram matrices. -/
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
variable {X Y r : Single}

def scaled (V r X : Single) := cov (rotZ (halfTurn r)) (cov V X)
def plus (r X Y : Single) := scaled (axes r (X-Y)) r X
def minus (r X Y : Single) := scaled (axes r (X-Y)) r Y
def coupling (r X Y : Single) := alignPhase (plus r X Y 0 1) (minus r X Y 0 1)
def common (r X Y : Single) := cov (rotZ (coupling r X Y))ᴴ (plus r X Y)

theorem equal_gram (hr : r ∈ SU B) (hx : Xᴴ=X) (hy : Yᴴ=Y)
    (ht : X.trace=Y.trace) (hd : X.det=Y.det)
    (hm : (r*(X-Y)).trace.im = 0) :
    common r X Y = cov (rotZ (coupling r X Y)) (minus r X Y) := by
  let V := axes r (X-Y)
  have hv := uu (axes_special r (X-Y))
  have he : cov V (X-Y) 0 0 = 0 := axes_orthogonal hr
    ⟨by rw [conjTranspose_sub,hx,hy],by rw [trace_sub,ht,sub_self]⟩ hm
  rw [cov,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,sub_eq_zero] at he
  have ha : cov (rotZ (halfTurn r)) (cov V X) 0 0 = cov (rotZ (halfTurn r)) (cov V Y) 0 0 := by
    simp [cov,rotZ,diagonal_mul,mul_diagonal,he]
  exact align_eq (cov_h (cov_h hx)) (cov_h (cov_h hy))
    (by unfold plus minus scaled;rw [cov_trace (z_unit _),cov_trace (z_unit _),cov_trace hv,cov_trace hv,ht])
    (by unfold plus minus scaled;rw [cov_det (z_unit _),cov_det (z_unit _),cov_det hv,cov_det hv,hd]) ha

theorem different (h : X ≠ Y)
    (p : common r X Y = cov (rotZ (coupling r X Y)) (minus r X Y)) :
    ¬ Sc (common r X Y) := by
  rintro ⟨c,e⟩
  have v : plus r X Y ≠ minus r X Y :=
    cov_neq (z_unit _) (cov_neq (uu (axes_special _ _)) h)
  apply v
  let t := coupling r X Y
  apply (uncov (z_unit t).adj _).symm.trans
  apply Eq.trans _ (uncov (z_unit t) _)
  change cov ((rotZ t)ᴴ)ᴴ (common r X Y) = cov (rotZ t)ᴴ (cov (rotZ t) (minus r X Y))
  rw [show cov (rotZ t) (minus r X Y) = common r X Y from p.symm,e]
  simp only [cov,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,conjTranspose_conjTranspose,
    (z_unit t).right,show (rotZ t)ᴴ*rotZ t=1 from z_unit t]

end SU8.GateRun
