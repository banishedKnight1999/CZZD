import SU8.ProjectiveCubic

/-! The affine chart is a nonzero univariate polynomial of
degree at most three. A root at infinity is handled separately. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Polynomial
variable {g : Data}

theorem homogeneous (g : Data) (a b t : ℝ) :
    cubic g (t*a) (t*b) = t^3 * cubic g a b := by
  simp only [cubic,dot,Finset.mul_sum,term]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin 4) : rd g.x g.y (t*a) (t*b) j = t * rd g.x g.y a b j := by
    unfold rd;ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem
    (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  ring

def affine (g : Data) : ℝ[X] :=
  ∑ i, C (scalarRow g.t i * g.s i) * ∏ j ∈ Finset.univ.erase i,
    (C (-g.y j)+C (g.x j)*X)

theorem eval_chart (g : Data) (b : ℝ) : (affine g).eval b = cubic g 1 b := by
  simp [affine,eval_finset_sum,eval_prod,cubic,dot,term,rd,mul_assoc]

theorem degree_chart (g : Data) : (affine g).natDegree ≤ 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le).trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  apply (Finset.sum_le_sum (g:=fun _ => (1:ℕ)) _).trans
  · simp
  intro j _
  apply natDegree_add_le_of_degree_le
  · simp
  apply natDegree_mul_le.trans
  simp

theorem dehomogenize (g : Data) {a : ℝ} (h : a ≠ 0) (b : ℝ) :
    cubic g a b = a^3 * (affine g).eval (b/a) := by
  rw [eval_chart,← homogeneous,mul_one,mul_div_cancel₀ _ h]

theorem nonzero_chart (h : Valid g) : affine g ≠ 0 := by
  intro e
  obtain ⟨a,b,t⟩ := cubic_nonzero h
  have c : Continuous (fun r => cubic g r b) := by
    simp [cubic,dot,Fin.sum_univ_four,cof,rd]
    fun_prop
  have k : (fun r => cubic g r b) = (fun _ => 0) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) c continuous_const
    intro r hr
    have w : r ≠ 0 := hr
    change cubic g r b = 0
    rw [dehomogenize g w,e,eval_zero,mul_zero]
  exact t (congrFun k a)

theorem finite_roots (h : Valid g) : {b | cubic g 1 b = 0}.Finite := by
  simpa only [IsRoot,eval_chart] using finite_setOf_isRoot (nonzero_chart h)

end SU8.InputCubic
