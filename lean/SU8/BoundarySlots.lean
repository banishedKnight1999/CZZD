import SU8.ProgramFields

/-! Multiply adjacent local frames before writing the slots
on either side of the middle two steps. -/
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
def post (x : Full) (a b : Circle) :=
  extract (frame x * basis a b) (su_mul (su_frame x) (LeftBorder.su_basis a b))
def pre (x : Full) (a b : Circle) :=
  extract ((basis a b)ᴴ * frame x) (su_mul (su_adj (LeftBorder.su_basis a b)) (su_frame x))

theorem post_pair (x y : Full) (a b c e : Circle) :
    localPair (post x a c) (post y b e) = localPair x y * twoBasis a b c e := by
  rw [localPair,post,post,extract_frame,extract_frame,localPair,twoBasis,mul_kronecker_mul]

theorem pre_pair (x y : Full) (a b c e : Circle) :
    localPair (pre x a c) (pre y b e) = ((basis a c)ᴴ ⊗ₖ (basis b e)ᴴ) * localPair x y := by
  rw [localPair,pre,pre,extract_frame,extract_frame,localPair,mul_kronecker_mul]

variable {v : Samples → Full} {a b : Samples → Circle}

theorem post_cost (f : Ok live v) (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => post (v d) (a d) (b d)) :=
  extract_cost (f.frame.mul (x.basis g))
    (fun d => su_mul (su_frame (v d)) (LeftBorder.su_basis (a d) (b d)))

theorem pre_cost (f : Ok live v) (x : Ok live a) (g : Ok live b) :
    Ok live (fun d => pre (v d) (a d) (b d)) :=
  extract_cost ((x.basis g).adj.mul f.frame)
    (fun d => su_mul (su_adj (LeftBorder.su_basis (a d) (b d))) (su_frame (v d)))

variable {UL UR : Single} {Q₀ Q₁ Q₂ Q₃ : Pair}
def stitched (h : Boundaries UL UR Q₀ Q₁ Q₂ Q₃) :=
  stitch h.leftTable h.rightTable (post h.xl h.ξ h.r) (post h.yl h.η h.t)
    (pre h.xr h.ξ h.s) (pre h.yr h.η h.w) h.a h.b

def prepared (h : Boundaries UL UR Q₀ Q₁ Q₂ Q₃) :
    Triples (stitched h) UL UR Q₀ Q₁ Q₂ Q₃ :=
  ⟨h.v,twist h.ξ h.η h.r h.t h.a,twist h.ξ h.η h.s h.w h.b,
    localPair h.xl h.yl,localPair h.xr h.yr,h.ξ,h.η,h.r,h.s,h.t,h.w,
    diagonal_unit h.unit,twist_unit _ _ _ _ _,twist_unit _ _ _ _ _,
    post_pair _ _ _ _ _ _,pre_pair _ _ _ _ _ _,
    twist_left h.ξ h.η h.r h.t h.a,twist_right h.ξ h.η h.s h.w h.b,
    by rw [stitched,stitch_left];exact h.left,
    by rw [stitched,stitch_right];exact h.right⟩

end SU8.Emission
