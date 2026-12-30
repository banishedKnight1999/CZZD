import SU8.PlaneFactors

/-! Transport every input direction perpendicular to the chosen
normal through the two-axis gate. This fixes the correlation axis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.BellOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.CompiledCartan SU8.RightPlane SU8.LeftBorder SU8.Marker
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
variable {W : Pair}
def normal (W : Pair) (h : W ∈ SU P) :=
  cov (liftPair Wᴴ (adj h)).laᴴ pauliZ

def corr (W : Pair) (h : W ∈ SU P) :=
  cov (liftPair Wᴴ (adj h)).pa pauliZ

def horizontal (W : Pair) (h : W ∈ SU P) (b : Single) :=
  cov (liftPair Wᴴ (adj h)).la b 0 1

def vectorAt (W : Pair) (h : W ∈ SU P) (b : Single) :=
  let c := realChart Wᴴ (adj h)
  cov (liftPair Wᴴ (adj h)).pa (xy (firstXY (value c 1) (value c 0) (horizontal W h b)))

def otherAt (W : Pair) (h : W ∈ SU P) (b : Single) :=
  let c := realChart Wᴴ (adj h)
  cov (liftPair Wᴴ (adj h)).pb (xy (secondXY (value c 1) (value c 0) (horizontal W h b)))

theorem normal_axis (h : W ∈ SU P) : Axis (normal W h) :=
  axis_cov (uu (lifted_unit (adj h)).1).adj axis_z

theorem transport (h : W ∈ SU P) (t : (trace (Wᴴ * RightLayers.dual Wᴴ)).im = 0)
    {b : Single} (u : Axis b) (p : trace (normal W h * b) = 0) :
    let v := vectorAt W h b
    let d := corr W h
    let w := otherAt W h b
    RightPlane.Vec v ∧ Axis d ∧ RightPlane.Vec w ∧ trace (v*d) = 0 ∧
      W * (b ⊗ₖ (1:Single)) * Wᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w := by
  have e := lifted_eq (adj h) t
  obtain ⟨a,g,c,k⟩ := lifted_unit (adj h)
  have s := normal_plane (uu a) u.1 p
  refine ⟨vec_cov (uu c) (vec_xy _),axis_cov (uu c) axis_z,
    vec_cov (uu k) (vec_xy _),?_,?_⟩
  · simp only [vectorAt,corr,orth_cov (uu c),xy_z]
  have r (X : Pair) : W * X * Wᴴ = act Wᴴ X := by rw [act,conjTranspose_conjTranspose]
  have f (p q t : ℂ) : act (coreXY p q) (xy t ⊗ₖ (1:Single)) =
      (xy (firstXY p q t) ⊗ₖ (1:Single)) + (pauliZ ⊗ₖ xy (secondXY p q t)) := action_xy p q t
  rw [r,e,act_phase,act_mul,act_mul,act_local,s,cov_one (uu g),f,act_add,
    act_local,act_local,cov_one (uu k)]
  rfl

end SU8.BellOrder
