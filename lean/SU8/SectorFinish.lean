import SU8.SectorTransform
import SU8.FinalEdge

/-! # Undoing the two circle corrections and joining the three left layers

The middle edge 12 is fixed to the identity, and the two intervening
one-qubit changes on wire 3 are real rotations.
-/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

theorem y_adj_finish (r : Circle) : (y r)ᴴ = y (Reconstruct.flip r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y,frame,rotY,spin,Reconstruct.flip,Complex.star_def]

theorem dual_inverse (β : Circle) : dual oneC β * dual oneC (Reconstruct.flip β) = 1 := by
  rw [dual0,dual0,← z_adjoint,conjTranspose_conjTranspose,ctrl_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,(z_unit β).right,
    show (rotZ β)ᴴ * rotZ β = 1 from z_unit β,one_kronecker_one,← back_ctrl,back_one]

theorem remote_inverse (r : Circle) :
    tensor 1 1 (y r) * tensor 1 1 (y (Reconstruct.flip r)) = 1 := by
  rw [tensor_mul,← y_adj_finish,(un_of_su (y_su r)).right,Matrix.one_mul]
  rw [tensor,one_kronecker_one,one_kronecker_one]

theorem pair_inverse (t : Circle) : back (zz2 t) * back (zz2 (Reconstruct.flip t)) = 1 := by
  rw [back_mul,zz_flip,(zz2_unit t).right,back_one]

theorem retract {Q R : Gate} {β t r : Circle}
    (he : Q * dual oneC β * back (zz2 t) * tensor 1 1 (y r) = R) :
    Q = R * tensor 1 1 (y (Reconstruct.flip r)) * dual oneC (Reconstruct.flip β) *
      back (zz2 (Reconstruct.flip t)) := by
  rw [← he,Matrix.mul_assoc _ (tensor 1 1 (y r)),remote_inverse,Matrix.mul_one,
    Matrix.mul_assoc _ (dual oneC β),← spectator_comm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (dual oneC β),dual_inverse,Matrix.mul_one,
    Matrix.mul_assoc,pair_inverse,Matrix.mul_one]

theorem combine {T U : M} (hT : Un T) (hU : Un U) (e k : Circle) :
    ∃ (F V W X : M) (u v w a b c h : Circle),
      F ∈ SU B ∧ V ∈ SU B ∧ W ∈ SU B ∧ X ∈ SU B ∧
      tensor 1 fx 1 * quad T U e * back (sy k)ᴴ =
        tensor (rotZ u) F V * slab w v a * tensor 1 W (y h) *
          slab oneC b c * tensor 1 X 1 := by
  obtain ⟨u,v,w,a,b,β,t,r,F,hF,he⟩ := quad_layer hT hU e
  obtain ⟨A,C,c,hA,hC,hh⟩ := FinalEdge.absorb β t k fx su_fx
  change dual oneC (Reconstruct.flip β) * back (zz2 (Reconstruct.flip t) * (sy k)ᴴ) = _ at hh
  refine ⟨_,_,_,_,u,a,w,b,Reconstruct.flip β,c,Reconstruct.flip r,
    su_mul su_fx (su_z v),hF,hA,hC,?_⟩
  rw [retract he,← Matrix.mul_assoc (tensor 1 fx 1),Matrix.mul_assoc _ (back (zz2 _)),back_mul,
    ← Matrix.mul_assoc (tensor 1 fx 1),Matrix.mul_assoc _ (dual oneC _),hh]
  simp only [← Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_assoc _ (tensor 1 1 (y _)) (tensor 1 A 1),tensor_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem assembled {A : D} {H T U : M} {m o r n k : Circle}
    (ha : A ∈ SU P) (hh : H ∈ SU B) (e : Circle)
    (he : A * transform H m o r n k = (fx ⊗ₖ (1:M)) * blk T U) :
    TripleLeft A ((y e ⊗ₖ (1:M)) * (Aᵀ)ᴴ) := by
  obtain ⟨ht,hu,hx⟩ := realize_transform ha hh e he
  obtain ⟨F,V,W,X,u,v,w,a,b,c,h,hF,hV,hW,hX,hq⟩ := combine ht hu e k
  refine ⟨_,_,_,_,_,_,u,v,w,a,b,c,Reconstruct.flip r,h,Reconstruct.flip n,
    Reconstruct.flip o,hF,hV,hW,su_mul hX (su_mul (su_adj hh) (su_adj (su_z quarter))),
    su_adj su_fx,su_adj (y_su m),?_⟩
  rw [← show bar A = (Aᵀ)ᴴ from rfl,hx,hq,
    Matrix.mul_assoc _ (tensor 1 X 1) (tensor 1 _ (y n)ᴴ),tensor_mul,
    Matrix.one_mul,Matrix.one_mul,y_adj_finish n]

end SU8.Sectors
