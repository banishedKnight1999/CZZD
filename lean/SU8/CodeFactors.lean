import SU8.CodeSphere
import SU8.CodeMetric
import SU8.PhysicalAudit

/-! Error bounds for the actual two-by-two matrices and the eight
diagonal entries of each variable coupling in the manuscript. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Fiber SU8.Budget
open scoped ComplexConjugate
noncomputable section
namespace SU8.Encoding

variable {d p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def Approx (p : ℕ) (x y : Sphere d) :=
  ∃ s : ℝ, (s=1 ∨ s= -1) ∧ err s x y ≤ (d:ℝ)/denom p ^2

theorem factor {U V : Matrix ι ι ℂ} {x y : Sphere d} (h : Approx p x y)
    (u : Un U) (v : Un V) (hd : 1 ≤ d)
    (identity : ∀ s : ℝ, F ((s:ℂ) • U - V) ^ 2 = (Fintype.card ι : ℝ) * err s x y) :
    Near p U V d := by
  obtain ⟨s,hs,hx⟩ := h
  refine ⟨u,v,(s:ℂ),?_,?_⟩
  · rcases hs with rfl|rfl <;> simp [Signed]
  · have hn := denom_pos p
    have hr := root_nonneg (ι:=ι)
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    apply (sq_le_sq₀ (F_nonneg _) (by positivity)).mp
    rw [identity,mul_pow,root_sq,div_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hx.trans (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem full_near {x y : Full} (h : Approx p (fullEquiv x) (fullEquiv y)) :
    Near p (frame x) (frame y) 3 := by
  apply factor h (frame_unit _) (frame_unit _) (by decide)
  intro s
  rw [F_sq]
  simp [Fin.sum_univ_two,Fin.sum_univ_four,err,fullEquiv,frame,spin,B,Complex.sq_norm,
    Complex.normSq_apply,Complex.star_def]
  ring

theorem red_near {x y : Reduced} (h : Approx p (reducedEquiv x) (reducedEquiv y)) :
    Near p (zeroZ x) (zeroZ y) 2 := by
  rw [z_eq,z_eq]
  apply factor h (frame_unit _) (frame_unit _) (by decide)
  intro s
  rw [F_sq]
  simp [Fin.sum_univ_two,Fin.sum_univ_three,err,reducedEquiv,frame,full,spin,B,Complex.sq_norm,
    Complex.normSq_apply,Complex.star_def]
  ring

theorem y_near {x y : Circle} (h : Approx p (circleEquiv x) (circleEquiv y)) :
    Near p (Y x) (Y y) 1 := by
  rw [y_eq,y_eq]
  apply factor h (frame_unit _) (frame_unit _) (by decide)
  intro s
  rw [F_sq]
  simp [Fin.sum_univ_two,err,circleEquiv,frame,rotY,spin,B,Complex.sq_norm,
    Complex.normSq_apply,Complex.star_def]
  ring

theorem z_near {x y : Circle} (h : Approx p (circleEquiv x) (circleEquiv y)) :
    Near p (rotZ x) (rotZ y) 1 := by
  apply factor h (z_unit _) (z_unit _) (by decide)
  intro s
  rw [F_sq]
  simp [Fin.sum_univ_two,err,circleEquiv,rotZ,pick,B,diagonal_apply,Complex.sq_norm,
    Complex.normSq_apply,Complex.star_def]
  ring

theorem unit_of_SU {A : Matrix ι ι ℂ} (h : A ∈ SU ι) : Un A := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  exact h.1

theorem zz_near {x y : Circle} (e : T ≃ T) (h : Approx p (circleEquiv x) (circleEquiv y)) :
    Near p (eval (edge e x)) (eval (edge e y)) 1 := by
  apply factor h (unit_of_SU (letter_su _)) (unit_of_SU (letter_su _)) (by decide)
  intro s
  rw [F_sq,edge_diag,edge_diag]
  conv => rhs; rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply_eq]
    split <;> simp [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,err,
      circleEquiv,Fin.sum_univ_two] <;> ring
  · intro j _ ne; simp [diagonal_apply_ne _ (Ne.symm ne)]
  · simp

end SU8.Encoding
