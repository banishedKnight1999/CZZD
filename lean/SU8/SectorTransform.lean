import SU8.SectorPacket
import SU8.SectorMinus

/-! # Extraction of the controlled sector pair with its exact phases -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

theorem lift_first (A B' : M) :
    (A * B') ⊗ₖ (1:M) = (A ⊗ₖ (1:M)) * (B' ⊗ₖ (1:M)) := by
  rw [← mul_kronecker_mul,Matrix.one_mul]

theorem minus_extract {A : D} {H T U : M} {m o r n k : Circle}
    (hh : H ∈ SU B) (e : Circle)
    (he : A * transform H m o r n k = (fx ⊗ₖ (1:M)) * blk T U) :
    ((y e ⊗ₖ (1:M)) * bar A) * minusBranch H m o r n k =
      (fx ⊗ₖ (1:M)) *
        blk ((Complex.I * e.val) • bar U) ((-Complex.I * conj e.val) • bar T) := by
  have hb : bar (fx ⊗ₖ (1:M)) = bar fx ⊗ₖ (1:M) := by
    rw [bar,transpose_tensor,tensor_adj,transpose_one,conjTranspose_one];rfl
  have hm : minusBranch H m o r n k = bar (transform H m o r n k) * (iY ⊗ₖ (1:M)) :=
    (transform_minus hh m o r n k).symm
  rw [hm,← Matrix.mul_assoc,Matrix.mul_assoc _ (bar A),← bar_mul,he,bar_mul,hb,blk_bar,
    ← Matrix.mul_assoc,← lift_first,phase_fx,lift_first,lift_first,iY]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (xMinus ⊗ₖ _),exchange,blk_z,blk_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul,smul_smul,smul_smul,
    mul_comm e.val,mul_comm (conj e.val)]

theorem sy_unit (k : Circle) : Un (sy k) := by
  have h : Un (1:M) := by simp [Un]
  exact ((tensor_unit (un_of_su su_fx) h).mul (zz2_unit k)).mul
    (tensor_unit (un_of_su su_fx).adj h)

theorem transform_units {H : M} (hh : H ∈ SU B) (m o r n k : Circle) :
    Un (transform H m o r n k) ∧ Un (minusBranch H m o r n k) := by
  have l := (tensor_unit (un_of_su su_fx) (un_of_su (y_su m))).mul (zz2_unit o)
  have h := un_of_su hh
  have t := un_of_su (y_su n)
  exact ⟨(l.mul (tensor_unit h ((z_unit r).mul t))).mul (sy_unit k),
    (l.mul (tensor_unit ((z_unit imaginary).mul h) ((z_unit r).adj.mul t))).mul (sy_unit k)⟩

theorem realize_transform {A : D} {H T U : M} {m o r n k : Circle}
    (ha : A ∈ SU P) (hh : H ∈ SU B) (e : Circle)
    (he : A * transform H m o r n k = (fx ⊗ₖ (1:M)) * blk T U) :
    Un T ∧ Un U ∧ ctrl A ((y e ⊗ₖ (1:M)) * bar A) =
      tensor 1 fx 1 * quad T U e * back (sy k)ᴴ *
      tensor 1 (Hᴴ * (rotZ quarter)ᴴ) (y n)ᴴ *
      slab quarter (Reconstruct.flip r) (Reconstruct.flip o) * tensor 1 fxᴴ (y m)ᴴ := by
  obtain ⟨hp,hm⟩ := transform_units hh m o r n k
  have hF := tensor_unit (un_of_su su_fx) (show Un (1:M) by simp [Un])
  have ht := hF.adj.mul ((un_of_su ha).mul hp)
  rw [he,← Matrix.mul_assoc,show _ = _ from hF,Matrix.one_mul] at ht
  obtain ⟨hu,hv⟩ := blk_unit ht
  refine ⟨hu,hv,?_⟩
  rw [Matrix.mul_assoc _ _ (tensor 1 fxᴴ _),Matrix.mul_assoc _ _ (slab _ _ _ * _),
    Matrix.mul_assoc _ _ (tensor 1 _ _ * _),
    ← Matrix.mul_assoc (back _),← Matrix.mul_assoc (back _ * _),packet_split,
    show tensor 1 fx 1 = back (fx ⊗ₖ (1:M)) from rfl,quad,back_ctrl,ctrl_mul,ctrl_mul,
    ← he,← minus_extract hh e he,Matrix.mul_assoc,hp.right,Matrix.mul_one,Matrix.mul_assoc _ (minusBranch _ _ _ _ _ _),
    hm.right,Matrix.mul_one]

end SU8.Sectors
