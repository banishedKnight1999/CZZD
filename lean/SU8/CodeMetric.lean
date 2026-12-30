import SU8.Fiber
import SU8.Budget
import Mathlib.Analysis.Matrix
import Mathlib.Tactic.Positivity
import SU8.Word

/-! Frobenius error for products and tensor products of unitary matrices.
A single sign is carried through the entire circuit. -/
open Matrix SU8.Fiber SU8.Budget
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.Encoding

abbrev SquareOp (ι : Type) := Matrix ι ι ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def F (A : SquareOp ι) := Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)
def root (α : Type) [Fintype α] := Real.sqrt (Fintype.card α : ℝ)

theorem F_nonneg (A : SquareOp ι) : 0 ≤ F A := Real.sqrt_nonneg _
theorem F_sq (A : SquareOp ι) : F A ^ 2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  exact Real.sq_sqrt (by positivity)
theorem root_sq : root ι ^ 2 = (Fintype.card ι : ℝ) := by
  exact Real.sq_sqrt (by positivity)
theorem root_nonneg : 0 ≤ root ι := Real.sqrt_nonneg _

section
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem frob_eq (A : SquareOp ι) : F A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  simp only [F,Real.sqrt_eq_rpow,Real.rpow_two]

theorem F_tri (A B C : SquareOp ι) : F (A-C) ≤ F (A-B) + F (B-C) := by
  simp only [frob_eq]
  simpa only [sub_add_sub_cancel] using (norm_add_le (A-B) (B-C))

theorem F_neg (A : SquareOp ι) : F (-A) = F A := by
  simp only [frob_eq,norm_neg]
end

theorem F_trace (A : SquareOp ι) : F A = Real.sqrt (Aᴴ*A).trace.re := by
  have h (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  simp only [F,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    Matrix.conjTranspose_apply,h]
  rw [Finset.sum_comm]

theorem F_tensor (A : SquareOp ι) (B : SquareOp κ) : F (A ⊗ₖ B) = F A * F B := by
  unfold F
  rw [← Real.sqrt_mul (by positivity)]
  simp only [Fintype.sum_prod_type,kroneckerMap_apply,norm_mul,mul_pow]
  apply congrArg Real.sqrt
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem root_prod : root (ι × κ) = root ι * root κ := by
  simp [root,Fintype.card_prod,Real.sqrt_mul]

variable [DecidableEq ι] [DecidableEq κ]
theorem F_unit {A : SquareOp ι} (ha : Un A) : F A = root ι := by
  rw [F_trace,show Aᴴ*A = 1 from ha]
  simp [root,Matrix.trace]
theorem F_left {A : SquareOp ι} (ha : Un A) (B : SquareOp ι) : F (A*B) = F B := by
  rw [F_trace,F_trace,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Aᴴ,show Aᴴ*A = 1 from ha,Matrix.one_mul]
theorem F_right {A : SquareOp ι} (ha : Un A) (B : SquareOp ι) : F (B*A) = F B := by
  rw [F_trace,F_trace,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,Matrix.mul_assoc,ha.right,Matrix.mul_one]

theorem unitTensor {A : SquareOp ι} {B : SquareOp κ} (ha : Un A) (hb : Un B) : Un (A ⊗ₖ B) := by
  have h : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    ext i j
    simp only [conjTranspose_apply,kroneckerMap_apply,StarMul.star_mul];rw [mul_comm]
  rw [Un,h,← mul_kronecker_mul,show Aᴴ*A=1 from ha,show Bᴴ*B=1 from hb,one_kronecker_one]

def Signed (s : ℂ) := s = 1 ∨ s = -1
theorem Signed.mul {s t : ℂ} (hs : Signed s) (ht : Signed t) : Signed (s*t) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp [Signed]
theorem Signed.unit {s : ℂ} (hs : Signed s) {A : SquareOp ι} (ha : Un A) : Un (s • A) := by
  rcases hs with rfl | rfl <;> simpa [Un] using ha

def Near (p : ℕ) (A B : SquareOp ι) (d : ℕ) : Prop := Un A ∧ Un B ∧
  ∃ s : ℂ, Signed s ∧ F (s • A - B) ≤ root ι * (d / denom p)

variable {p d e : ℕ} {A A' B B' : SquareOp ι} {C C' : SquareOp κ}
theorem Near.refl (p : ℕ) {U : SquareOp ι} (hu : Un U) : Near p U U 0 := by
  exact ⟨hu,hu,1,Or.inl rfl,by simp [F]⟩

theorem Near.mul (a : Near p A A' d) (b : Near p B B' e) : Near p (A*B) (A'*B') (d+e) := by
  obtain ⟨u,u',s,hs,h⟩ := a
  obtain ⟨v,v',t,ht,g⟩ := b
  refine ⟨u.mul v,u'.mul v',s*t,hs.mul ht,?_⟩
  rw [show (s*t) • (A*B) = (s • A)*(t • B) by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]]
  apply (F_tri _ (A'*(t • B)) _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub,F_right (ht.unit v),F_left u',Nat.cast_add,add_div,mul_add]
  exact add_le_add h g

theorem Near.tensor (a : Near p A A' d) (b : Near p C C' e) :
    Near p (A ⊗ₖ C) (A' ⊗ₖ C') (d+e) := by
  obtain ⟨u,u',s,hs,h⟩ := a
  obtain ⟨v,v',t,ht,g⟩ := b
  refine ⟨unitTensor u v,unitTensor u' v',s*t,hs.mul ht,?_⟩
  rw [show (s*t) • (A ⊗ₖ C) = (s • A) ⊗ₖ (t • C) by
        rw [smul_kronecker,kronecker_smul,smul_smul]]
  apply (F_tri _ (A' ⊗ₖ (t • C)) _).trans
  rw [show (s • A) ⊗ₖ (t • C) - A' ⊗ₖ (t • C) = (s • A - A') ⊗ₖ (t • C) by
        ext; simp [sub_mul],
      show A' ⊗ₖ (t • C) - A' ⊗ₖ C' = A' ⊗ₖ (t • C-C') by ext; simp [mul_sub],
      F_tensor,F_tensor,F_unit u',F_unit (ht.unit v),root_prod,Nat.cast_add]
  have k := add_le_add (mul_le_mul_of_nonneg_right h (root_nonneg (ι:=κ)))
    (mul_le_mul_of_nonneg_left g (root_nonneg (ι:=ι)))
  exact k.trans_eq (by ring)

end SU8.Encoding
