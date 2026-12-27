import SU8.MarkDiag

/-! The signed Cartan compression on the three circles. -/
noncomputable section
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Cartan SU8.CenterBridge SU8.Word
open scoped Kronecker ComplexConjugate
namespace SU8.MarkCartan

theorem pc_bell (A : M4) (i j : Fin 3) :
    pc (toPair A) i j = (1/4:ℂ) * trace ((bellGen j)ᴴ * Aᵀ * bellGen i * A) := by
  rw [pc,toPair,← magic_generators,← magic_generators,
    Matrix.transpose_mul,Matrix.transpose_mul,conjTranspose_mul,conjTranspose_mul,
    ← Matrix.mul_assoc _ _ magicᴴ,trace_mul_comm _ magicᴴ]
  simp only [Matrix.mul_assoc]
  rfl

def entries (d : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![(d 0*d 1+d 2*d 3)/2,(d 0*d 2+d 1*d 3)/2,(d 0*d 3+d 1*d 2)/2]

/-- The six oriented edges in the signed Bell frame. -/
theorem bell_lookup (i : Fin 3) (a b : Fin 4) : bellGen i a b =
    if (i=0 ∧ ((a=0 ∧ b=1) ∨ (a=2 ∧ b=3))) ∨
       (i=1 ∧ ((a=0 ∧ b=2) ∨ (a=3 ∧ b=1))) ∨
       (i=2 ∧ ((a=0 ∧ b=3) ∨ (a=1 ∧ b=2))) then 1
    else if (i=0 ∧ ((b=0 ∧ a=1) ∨ (b=2 ∧ a=3))) ∨
       (i=1 ∧ ((b=0 ∧ a=2) ∨ (b=3 ∧ a=1))) ∨
       (i=2 ∧ ((b=0 ∧ a=3) ∨ (b=1 ∧ a=2))) then -1 else 0 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

set_option maxHeartbeats 1200000 in
theorem pc_diagonal (d : Fin 4 → ℂ) :
    pc (toPair (diagonal d)) = diagonal (entries d) := by
  ext i j
  rw [pc_bell,diagonal_transpose]
  have h (A B' : M4) (i j : Fin 4) :
      (A * diagonal d * B') i j = ∑ k, A i k * d k * B' k j := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal]
  simp only [trace,diag_apply,mul_diagonal,h,Fin.sum_univ_four,conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [bell_lookup,entries,diagonal_apply,Complex.star_def] <;> ring

theorem real_sq (x : S1) :
    (conj x.val ^ 2 + x.val ^ 2)/2 = (((x.val^2).re):ℂ) := by
  rw [← map_pow,add_comm,Complex.add_conj]
  push_cast
  ring

def cosines (x y z : S1) : Fin 3 → ℝ :=
  ![(x.val^2).re,(y.val^2).re,(z.val^2).re]

theorem entries_signs (x y z : S1) :
    entries (signs x y z) = fun i => (cosines x y z i : ℂ) := by
  funext i
  fin_cases i
  · calc
      _ = ((conj x.val ^ 2 + x.val ^ 2)/2) * (conj y.val * y.val) *
          (conj z.val * z.val) := by simp [entries,signs,quad2,quad3]; ring
      _ = _ := by rw [norm_cancel y.property,norm_cancel z.property,mul_one,mul_one,real_sq];rfl
  · calc
      _ = ((conj y.val ^ 2 + y.val ^ 2)/2) * (conj x.val * x.val) *
          (conj z.val * z.val) := by simp [entries,signs,quad2,quad3]; ring
      _ = _ := by rw [norm_cancel x.property,norm_cancel z.property,mul_one,mul_one,real_sq];rfl
  · calc
      _ = ((conj z.val ^ 2 + z.val ^ 2)/2) * (conj x.val * x.val) *
          (conj y.val * y.val) := by simp [entries,signs,quad2,quad3]; ring
      _ = _ := by rw [norm_cancel x.property,norm_cancel y.property,mul_one,mul_one,real_sq];rfl

theorem pc_central (x y z : S1) :
    pc (central x y z) = lift3 (diagonal (cosines x y z)) := by
  rw [← central_exact,pc_diagonal,entries_signs]
  ext i j
  change diagonal _ i j = ((diagonal (cosines x y z) i j : ℝ) : ℂ)
  by_cases he : i=j <;> simp [diagonal_apply,he]

theorem pc_one : pc 1 = 1 := by
  have e : toPair (diagonal (fun _ => (1:ℂ))) = 1 := by
    rw [diagonal_one,toPair,Matrix.mul_one,magic_cogram]
  rw [← e,pc_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [entries,diagonal_apply,Matrix.one_apply]

end SU8.MarkCartan
