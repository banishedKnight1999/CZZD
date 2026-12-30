import SU8.PolarChange
import Mathlib.Tactic.Module

/-! Reversing the sign of i transposes the observable. The odd
polar coefficient changes sign and the scalar equations are unchanged. -/
open Matrix SU8.Radical
noncomputable section
namespace SU8.PolarPolynomial
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {R : Type} [CommRing R]

def Blocks.mirror (o : Blocks R) : Blocks R := ⟨o.aᵀ,o.cᵀ,o.bᵀ,o.dᵀ⟩
def Split.mirror (o : Split R) : Split R := ⟨o.h₀ᵀ,o.h₁ᵀ,o.k₀ᵀ,-o.k₁ᵀ⟩

theorem split_mirror (z : R) (o : Blocks R) : split z o.mirror = (split z o).mirror := by
  simp only [Blocks.mirror,split,Split.mirror,transpose_add,transpose_sub,transpose_smul,
    add_comm o.cᵀ o.bᵀ,← smul_neg,neg_sub]

theorem cubic_mirror (W : R) (H J : M 4 R) :
    cubic W Hᵀ Jᵀ = cubic W H J := by
  simp only [cubic,← transpose_mul,trace_transpose]
  rw [trace_mul_comm (J*J), Matrix.mul_assoc]

theorem gram₀_mirror (W : R) (A B : M 4 R) :
    gram₀ W Aᵀ (-Bᵀ) = (gram₀ W A B)ᵀ := by
  simp only [gram₀,neg_mul_neg,transpose_sub,transpose_smul,transpose_mul]

theorem gram₁_mirror (A B : M 4 R) :
    gram₁ Aᵀ (-Bᵀ) = (gram₁ A B)ᵀ := by
  simp only [gram₁,Matrix.neg_mul,Matrix.mul_neg,transpose_sub,transpose_mul]
  abel

theorem product_mirror (W : R) (D E : M 4 R) :
    productPair W Dᵀ Eᵀ = productPair W D E := by
  simp only [productPair,← transpose_mul,trace_transpose]

theorem polar₀_mirror (W s : R) (A B : M 4 R) :
    polar₀ W s Aᵀ (-Bᵀ) (gram₀ W A B)ᵀ (gram₁ A B)ᵀ =
      (polar₀ W s A B (gram₀ W A B) (gram₁ A B))ᵀ := by
  have h : gram₀ W A B * A - W • (gram₁ A B * B) =
      A * gram₀ W A B + W • (B * gram₁ A B) := by
    simp only [gram₀,gram₁,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,smul_sub]
    abel
  rw [polar₀,polar₀,← transpose_mul,Matrix.neg_mul,← transpose_mul,smul_neg,← sub_eq_add_neg,
    ← transpose_smul W,← transpose_sub,h,transpose_sub,transpose_smul,transpose_smul]

theorem polar₁_mirror (W s : R) (A B : M 4 R) :
    polar₁ s Aᵀ (-Bᵀ) (gram₀ W A B)ᵀ (gram₁ A B)ᵀ =
      -(polar₁ s A B (gram₀ W A B) (gram₁ A B))ᵀ := by
  have h : gram₁ A B * A - gram₀ W A B * B = -(A * gram₁ A B + B * gram₀ W A B) := by
    simp only [gram₀,gram₁,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,smul_sub]
    abel
  rw [polar₁,polar₁,← transpose_mul,Matrix.neg_mul,← transpose_mul,← sub_eq_add_neg,
    ← transpose_sub,h,transpose_sub,transpose_smul,transpose_smul,smul_neg,transpose_neg,smul_neg]
  abel

theorem wedge_mirror (U V : Family R) (A B : M 4 R) :
    wedge V U Aᵀ Bᵀ = (wedge U V A B)ᵀ := by
  ext i j
  change half R^2 * ((U j)ᵀ * Aᵀᵀ * V i * Bᵀ).trace =
    half R^2 * ((V i)ᵀ * Aᵀ * U j * B).trace
  rw [← trace_transpose ((V i)ᵀ * Aᵀ * U j * B), transpose_mul,transpose_mul,transpose_mul,
    transpose_transpose,transpose_transpose,trace_mul_comm _ Bᵀ,Matrix.mul_assoc (U j)ᵀ]

theorem score_mirror (X Y : M 3 R) : score Xᵀ (-Yᵀ) = score X Y := by
  have h : -Yᵀ*Xᵀ-Xᵀ*(-Yᵀ) = (Y*X-X*Y)ᵀ := by
    rw [Matrix.neg_mul,Matrix.mul_neg,transpose_sub,transpose_mul,transpose_mul]
    abel
  simp only [score,h,transpose_transpose,add_comm]

theorem reduced_mirror (W : R) (U V : Family R) (A B : M 4 R) :
    reduced W V U Aᵀ (-Bᵀ) = reduced W U V A B := by
  have n₁ (L K : M 4 R) : wedge V U (-L) K = -wedge V U L K := by
    ext i j; simp only [wedge,transpose_neg,Matrix.mul_neg,Matrix.neg_mul,trace_neg,
      neg_apply,mul_neg]
  have n₂ (L K : M 4 R) : wedge V U L (-K) = -wedge V U L K := by
    ext i j; simp only [wedge,Matrix.mul_neg,trace_neg,neg_apply,mul_neg]
  simp only [reduced,n₁,n₂,neg_neg,wedge_mirror,← transpose_smul,← transpose_add,
    ← neg_add,score_mirror]

theorem marker_mirror (W q : R) (U V : Family R) (A B L J : M 4 R) :
    marker W q V U Aᵀ (-Bᵀ) Lᵀ (-Jᵀ) = marker W q U V A B L J := by
  have e (X Y : M 4 R) : affine q Xᵀ Yᵀ = (affine q X Y)ᵀ := by
    simp only [affine,transpose_map,transpose_add,transpose_smul]
  have n : affine q (-Jᵀ) (-Bᵀ) = -(affine q J B)ᵀ := by
    rw [← e];simp only [affine,map_neg,smul_neg,neg_add]
  rw [marker,marker,e,n,reduced_mirror]

def entries (W q : R) (U V : Family R) (A B L J : M 4 R) :=
  ((marker W q U V A B L J).a,(marker W q U V A B L J).b)

theorem entries_mirror (W q : R) (U V : Family R) (A B L J : M 4 R) :
    entries W q V U Aᵀ (-Bᵀ) Lᵀ (-Jᵀ) = entries W q U V A B L J := by
  rw [entries,entries,marker_mirror]

theorem terms_mirror (W : R) (U V : Family R) (o : Split R) :
    terms W V U o.mirror = terms W U V o := by
  have ea (q : R) (U V : Family R) (A B L J : M 4 R) :
      (marker W q U V A B L J).a = (entries W q U V A B L J).1 := rfl
  have eb (q : R) (U V : Family R) (A B L J : M 4 R) :
      (marker W q U V A B L J).b = (entries W q U V A B L J).2 := rfl
  simp only [terms,ea,eb,Split.mirror,cubic_mirror,gram₀_mirror,gram₁_mirror,
    product_mirror,sumPair,trace_transpose,polar₀_mirror,polar₁_mirror,entries_mirror]

end SU8.PolarPolynomial
