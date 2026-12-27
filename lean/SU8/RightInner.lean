import SU8.RightSpin
import SU8.RightTilt
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

open SU8.RightPlane SU8.RightTilt

/-- Change only the free first coupling of the second layer. -/
def tilted (k : Layer) (t : Circle) : Layer := {k with x := times (flip t) k.x}

theorem tilted_pos (k : Layer) (t : Circle) :
    (tilted k t).pos = ((rotZ t)ᴴ ⊗ₖ (1:Single)) * k.pos := by
  simp only [tilted,Layer.pos,← rotZ_mul,← z_adjoint,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul]

theorem tilted_neg (k : Layer) (t : Circle) :
    (tilted k t).neg = (rotZ t ⊗ₖ (1:Single)) * k.neg := by
  simp only [tilted,Layer.neg,← z_adjoint,← rotZ_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul]
  rw [z_adjoint k.x,z_comm]

theorem right_inner {R S : Pair} (hr : R ∈ SU P) (hs : S ∈ SU P)
    (hg : RightAlignment.good (Rᴴ*S)) :
    ∃ (l k : Layer) (U W : Pair) (b v d w : Single) (c s : ℝ),
      U ∈ SU P ∧ W ∈ SU P ∧ Axis b ∧ Vec v ∧ Axis d ∧ Vec w ∧
      trace (v * d) = 0 ∧ c^2+s^2=1 ∧
      U = W * (RightTilt.turn c s b ⊗ₖ (1:Single)) ∧
      W * (b ⊗ₖ (1:Single)) * Wᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w ∧
      U * (k.pos*l.pos) = R ∧ W * (k.neg*l.neg) = S := by
  obtain ⟨l,k,U,W,Q,hu,hw,hq,_,he,ht,hR,hS⟩ := right_raw hr hs hg
  obtain ⟨t,b,v,d,w,c,s,hp,hm,hb,hv,hd,hw',ho,hcs,hu',hw''⟩ :=
    from_trace hu hw hq he ht
  refine ⟨l,tilted k t,_,_,b,v,d,w,c,s,hp,hm,hb,hv,hd,hw',ho,hcs,hu',hw'',?_,?_⟩
  · rw [tilted_pos,Matrix.mul_assoc ((rotZ t)ᴴ ⊗ₖ (1:Single)),Matrix.mul_assoc U,
      ← Matrix.mul_assoc (rotZ t ⊗ₖ (1:Single)),← mul_kronecker_mul,(z_unit t).right,
      Matrix.one_mul,one_kronecker_one,Matrix.one_mul,hR]
  · rw [tilted_neg,Matrix.mul_assoc (rotZ t ⊗ₖ (1:Single)),Matrix.mul_assoc W,
      ← Matrix.mul_assoc ((rotZ t)ᴴ ⊗ₖ (1:Single)),← mul_kronecker_mul,
      show (rotZ t)ᴴ*rotZ t=1 from z_unit t,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,hS]

end SU8.RightLayers
