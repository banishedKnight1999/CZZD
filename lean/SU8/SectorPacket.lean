import SU8.SectorLayer

/-! # The two branches of the change of basis in (7.16) and (7.17) -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

def minusBranch (H : M) (m o r n k : Circle) : D :=
  (fx ⊗ₖ y m) * zz2 o * ((rotZ imaginary * H) ⊗ₖ ((rotZ r)ᴴ * y n)) * sy k

theorem quarter_sq : rotZ quarter * rotZ quarter = rotZ imaginary := by
  rw [rotZ_mul]
  have he : times quarter quarter = imaginary := by
    apply Subtype.ext
    change quarter.val * quarter.val = Complex.I
    have h := conj_unit quarter
    rw [← quarter_conj] at h
    linear_combination Complex.I*h + (quarter.val*quarter.val)*Complex.I_sq
  rw [he]

theorem zz_flip (o : Circle) : zz2 (Reconstruct.flip o) = (zz2 o)ᴴ := by
  rw [zz2,zz2,diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  by_cases h : i.1 = i.2 <;> simp [h,Reconstruct.flip,Complex.star_def]

theorem slab_split (r o : Circle) :
    slab quarter (Reconstruct.flip r) (Reconstruct.flip o) =
      ctrl ((rotZ quarter ⊗ₖ (rotZ r)ᴴ) * (zz2 o)ᴴ)
           (((rotZ quarter)ᴴ ⊗ₖ rotZ r) * (zz2 o)ᴴ) := by
  rw [slab,spectator_comm,dual,back_ctrl,ctrl_mul,zz_flip,
    ← z_adjoint,← z_adjoint,← z_adjoint,← z_adjoint,conjTranspose_conjTranspose]

theorem packet_split (H : M) (m o r n k : Circle) :
    back (sy k)ᴴ * tensor 1 (Hᴴ * (rotZ quarter)ᴴ) (y n)ᴴ *
      slab quarter (Reconstruct.flip r) (Reconstruct.flip o) * tensor 1 fxᴴ (y m)ᴴ =
    ctrl (transform H m o r n k)ᴴ (minusBranch H m o r n k)ᴴ := by
  have qp : (rotZ quarter)ᴴ * rotZ quarter = 1 := z_unit _
  have qm : (rotZ quarter)ᴴ * (rotZ quarter)ᴴ = (rotZ imaginary)ᴴ := by
    rw [← conjTranspose_mul,quarter_sq]
  have local_back (A B' : M) : tensor 1 A B' = back (A ⊗ₖ B') := rfl
  simp only [local_back,back_ctrl,slab_split,ctrl_mul,transform,minusBranch,
    conjTranspose_mul,conjTranspose_conjTranspose,tensor_adj,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (_ ⊗ₖ (y n)ᴴ) (rotZ quarter ⊗ₖ _),
    ← Matrix.mul_assoc (_ ⊗ₖ (y n)ᴴ) ((rotZ quarter)ᴴ ⊗ₖ _)]
  simp only [← mul_kronecker_mul,Matrix.mul_assoc,qp,qm,Matrix.mul_one]

def xMinus : M := !![0,-Complex.I;-Complex.I,0]

theorem phase_fx (e : Circle) : y e * bar fx = fx * rotZ e * xMinus := by
  unfold fx
  generalize Real.sqrt 2 / 2 = r
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [y,frame,rotY,spin,bar,xMinus,
      rotZ,pick,diagonal_apply,Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

theorem exchange (T U : M) :
    (xMinus ⊗ₖ (1:M)) * blk T U * (!![0,1;-1,0] ⊗ₖ (1:M)) =
      blk (Complex.I • U) (-Complex.I • T) := by
  have a : xMinus * pzero * !![0,1;-1,0] = -Complex.I • pone := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [xMinus,pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have b : xMinus * pone * !![0,1;-1,0] = Complex.I • pzero := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [xMinus,pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  rw [blk,mul_add,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,a,b,Matrix.one_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_one,blk,add_comm]
  ext i j; simp [mul_left_comm,mul_assoc]
end SU8.Sectors
