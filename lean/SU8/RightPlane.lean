import SU8.RightPlaneParity

/-! # From (9.7) to the plane in (9.8)
A direction is a traceless Hermitian matrix of determinant −1.
Orthogonality is the vanishing trace of a product.  The second vector
may vanish; the normal and the correlation axis always have unit length.
-/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open SU8.LeftBorder SU8.RightLayers SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

theorem vec_cov {A X : Single} (ha : Un A) (hx : Vec X) : Vec (cov A X) :=
  ⟨cov_h hx.1,(cov_trace ha X).trans hx.2⟩

theorem axis_cov {A X : Single} (ha : Un A) (hx : Axis X) : Axis (cov A X) :=
  ⟨vec_cov ha hx.1,(cov_det ha X).trans hx.2⟩

theorem orth_cov {A : Single} (ha : Un A) (X Y : Single) :
    trace (cov A X * cov A Y) = trace (X * Y) := by
  rw [← cov_mul ha,cov_trace ha]

theorem normal_plane {A b : Single} (ha : Un A) (hb : Vec b)
    (hp : trace (cov Aᴴ pauliZ * b) = 0) :
    cov A b = xy (cov A b 0 1) := by
  apply of_z_orthogonal (vec_cov ha hb)
  rw [← orth_cov ha] at hp
  have h : cov A (cov Aᴴ pauliZ) = pauliZ := by
    simpa using uncov ha.adj pauliZ
  rwa [h] at hp

def act (A X : Pair) : Pair := Aᴴ * X * A

theorem act_mul (A B' X : Pair) : act (A * B') X = act B' (act A X) := by
  simp only [act,conjTranspose_mul,Matrix.mul_assoc]

theorem act_local (A B' X Y : Single) :
    act (A ⊗ₖ B') (X ⊗ₖ Y) = cov A X ⊗ₖ cov B' Y := by
  rw [act,cov,cov,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul]

theorem cov_one {B' : Single} (hb : Un B') : cov B' 1 = 1 := by
  rw [cov,Matrix.mul_one]
  exact hb

theorem act_add (A X Y : Pair) : act A (X + Y) = act A X + act A Y := by
  rw [act,act,act,Matrix.mul_add,Matrix.add_mul]

theorem act_phase (z : S1) (A X : Pair) : act (z.val • A) X = act A X := by
  rw [act,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,norm_cancel z.property,one_smul,act]

/-- A single plane works for all equatorial inputs in the restored frame.
Neither the equatorial coordinate nor the spectator vector is normalized. -/
theorem direction {W : Pair} (hw : W ∈ SU P)
    (ht : (trace (Wᴴ * (J * (Wᴴ)ᵀ * J))).im = 0) :
    ∃ r : Single, Axis r ∧
      ∀ b : Single, Axis b → trace (r * b) = 0 →
      ∃ v d w : Single, Vec v ∧ Axis d ∧ Vec w ∧ trace (v * d) = 0 ∧
        W * (b ⊗ₖ (1:Single)) * Wᴴ = (v ⊗ₖ (1:Single)) + (d ⊗ₖ w) := by
  obtain ⟨A,B',C,D,p,q,z,ha,hb,hc,hd,he⟩ := cartan_xy (adj hw) ht
  refine ⟨_,axis_cov (uu ha).adj axis_z,?_⟩
  intro b hbb hp
  let t := cov A b 0 1
  have ht' : cov A b = xy t := normal_plane (uu ha) hbb.1 hp
  refine ⟨_,_,_,vec_cov (uu hc) (vec_xy (firstXY p q t)),axis_cov (uu hc) axis_z,
    vec_cov (uu hd) (vec_xy (secondXY p q t)),?_,?_⟩
  · rw [orth_cov (uu hc),xy_z]
  · have hu (X : Pair) : W * X * Wᴴ = act Wᴴ X := by rw [act,conjTranspose_conjTranspose]
    have hg : act (coreXY p q) (xy t ⊗ₖ (1:Single)) =
        (xy (firstXY p q t) ⊗ₖ (1:Single)) + (pauliZ ⊗ₖ xy (secondXY p q t)) :=
      action_xy p q t
    rw [hu,he,act_phase,act_mul,act_mul,act_local,ht',cov_one (uu hb),
      hg,act_add,act_local,act_local,cov_one (uu hd)]

end SU8.RightPlane
