import SU8.Sectors
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge SU8.Sectors
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalEdge

theorem fork {X Y : M} (hx : X ∈ SU B) (hy : Y ∈ SU B) :
    ∃ (a b : M) (c : Circle), a ∈ SU B ∧ b ∈ SU B ∧
      X = a * rotZ c * b ∧ Y = a * rotZ (flip c) * b := by
  have h := su_mul hx (su_adj hy)
  obtain ⟨z,hz⟩ := z_turn h
  obtain ⟨r,w,hR⟩ := sym_diag (su_mul (su_mul (su_adj (su_z z)) h) (su_z z)) hz
  obtain ⟨c,hc⟩ := z_square w
  let a := rotZ z * y r
  have ha := su_mul (su_z z) (y_su r)
  have ha' : Un a := un_of_su ha
  have h' : aᴴ * (X * Yᴴ) * a = rotZ w := by
    rw [← hR]
    simp only [a,conjTranspose_mul,Matrix.mul_assoc]
  refine ⟨a,rotZ c * aᴴ * Y,c,ha,su_mul (su_mul (su_z c) (su_adj ha)) hy,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc a (rotZ c),hc,← h',
        ← Matrix.mul_assoc a (aᴴ * (X * Yᴴ)) a,← Matrix.mul_assoc a aᴴ,ha'.right,Matrix.one_mul,
        Matrix.mul_assoc _ a,ha'.right,Matrix.mul_one,Matrix.mul_assoc,
        show Yᴴ * Y = 1 from un_of_su hy,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc a (rotZ _),rotZ_inverse,
        Matrix.mul_one,ha'.right,Matrix.one_mul]

def H (a b : M) : D := a ⊗ₖ pzero + b ⊗ₖ pone

theorem prod (a b c d : M) : H a b * H c d = H (a*c) (b*d) := by
  have h00 : pzero * pzero = pzero := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,Matrix.mul_apply,Fin.sum_univ_two]
  have h01 : pzero * pone = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h10 : pone * pzero = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h11 : pone * pone = pone := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pone,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [H,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    h00,h01,h10,h11,kronecker_zero,zero_add,add_zero]

theorem both (a : M) : a ⊗ₖ (1:M) = H a a := by
  rw [H,← kronecker_add,show pzero+pone=1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone]]

theorem diag (c : Circle) : zz2 c = H (rotZ c) (rotZ (flip c)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [H,zz2,rotZ,diagonal_apply,pick,Complex.star_def,Reconstruct.flip,pzero,pone] <;>
      intro he <;> exact False.elim (by revert he; decide)

def S (f : M) (z : Circle) := (f ⊗ₖ (1:M)) * zz2 z * (fᴴ ⊗ₖ (1:M))

theorem short (t k : Circle) (f : M) (hf : f ∈ SU B) :
    ∃ (a b : M) (c : Circle), a ∈ SU B ∧ b ∈ SU B ∧
      zz2 (flip t) * (S f k)ᴴ = (a ⊗ₖ (1:M)) * zz2 c * (b ⊗ₖ (1:M)) := by
  have z : (zz2 k)ᴴ = zz2 (flip k) := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases hi : i.1=i.2 <;> simp [zz2,Complex.star_def,Reconstruct.flip,hi]
    · simp [zz2,diagonal_apply,h,Ne.symm h]
  have he (u v : Circle) := su_mul (su_z u) (su_mul (su_mul hf (su_z v)) (su_adj hf))
  obtain ⟨a,b,c,ha,hb,hx,hy⟩ := fork (he (flip t) (flip k)) (he (flip (flip t)) (flip (flip k)))
  refine ⟨a,b,c,ha,hb,?_⟩
  rw [S,conjTranspose_mul,conjTranspose_mul,z,tensor_adj,tensor_adj,
    conjTranspose_conjTranspose,conjTranspose_one]
  simp only [both,diag,prod,← Matrix.mul_assoc f,hx,hy]

theorem across (x : Circle) (a : M) :
    dual oneC x * back (a ⊗ₖ (1:M)) = back (a ⊗ₖ (1:M)) * dual oneC x := by
  have h : flip oneC = oneC := Subtype.ext (by simp [oneC,Reconstruct.flip])
  simp only [dual,h,rotZ_one,back_ctrl,ctrl_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem absorb (β t k : Circle) (f : M) (hf : f ∈ SU B) :
    ∃ (a b : M) (c : Circle), a ∈ SU B ∧ b ∈ SU B ∧
      dual oneC (flip β) * back (zz2 (flip t) * (S f k)ᴴ) =
        tensor 1 a 1 * slab oneC (flip β) c * tensor 1 b 1 := by
  obtain ⟨a,b,c,ha,hb,he⟩ := short t k f hf
  refine ⟨a,b,c,ha,hb,?_⟩
  rw [he,← back_mul,← back_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,across,
    Matrix.mul_assoc _ (dual oneC _),← spectator_comm,slab]
  rfl
end SU8.FinalEdge
