import SU8.SectorDiag
import SU8.SectorTransform
import SU8.FinalEdge
import SU8.RightAxisPair

/-!
Block proof of §§7.13--7.16. Equal traces of the two diagonal blocks of
X² give the phase alignment, including singular blocks. After alignment
X²=I is exactly the normality/commutation condition on the two blocks.
No rank-factorization or division by a Pauli coefficient is needed.
-/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge SU8.Cartan
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Sectors

def part (X : D) (i j : B) : M := Matrix.of fun k l => X (i,k) (j,l)

theorem part_ext {X Y : D} (h : ∀ i j, part X i j = part Y i j) : X = Y := by
  ext ⟨i,k⟩ ⟨j,l⟩; exact congrArg (fun A : M => A k l) (h i j)

theorem part_mul (X Y : D) (i j : B) :
    part (X*Y) i j = part X i 0 * part Y 0 j + part X i 1 * part Y 1 j := by
  ext k l
  simp [part,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem part_adj (X : D) (i j : B) : part Xᴴ i j = (part X j i)ᴴ := by
  ext k l; rfl

theorem part_one (i j : B) : part 1 i j = if i=j then 1 else 0 := by
  ext k l
  by_cases he : i=j <;> simp [part,one_apply,he]

theorem part_trace (X : D) :
    X.trace = (part X 0 0).trace + (part X 1 1).trace := by
  simp [trace,part,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem part_blk (A C : M) (i j : B) :
    part (blk A C) i j = if i=j then (if i=0 then A else C) else 0 := by
  ext k l
  fin_cases i <;> fin_cases j <;> simp [blk,part,pzero,pone]

theorem part_conj (X : D) (A C : M) (i j : B) :
    part ((blk A C)ᴴ * X * blk A C) i j =
      (if i=0 then A else C)ᴴ * part X i j * (if j=0 then A else C) := by
  fin_cases i <;> fin_cases j <;> simp [part_mul,part_adj,part_blk]

theorem part_rotate (X : D) (R : M) (i j : B) :
    part (((1:M) ⊗ₖ R)ᴴ * X * ((1:M) ⊗ₖ R)) i j = Rᴴ * part X i j * R := by
  rw [blk_back,part_conj,ite_self,ite_self]

structure Reflect (X : D) : Prop where
  herm : Xᴴ = X
  sq : X * X = 1
  tr : X.trace = 0

theorem Reflect.move {X U : D} (h : Reflect X) (hu : Un U) :
    Reflect (Uᴴ * X * U) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.herm,Matrix.mul_assoc]
  · rw [conj_product hu,h.sq,Matrix.mul_one]; exact hu
  · rw [trace_mul_comm,← Matrix.mul_assoc,hu.right,Matrix.one_mul,h.tr]

theorem Reflect.hpart {X : D} (h : Reflect X) (i j : B) :
    (part X i j)ᴴ = part X j i := by rw [← part_adj,h.herm]

theorem Reflect.blocks {X : D} (h : Reflect X) :
    part X 0 0 * part X 0 0 + part X 0 1 * (part X 0 1)ᴴ = 1 ∧
    part X 0 0 * part X 0 1 + part X 0 1 * part X 1 1 = 0 ∧
    (part X 0 1)ᴴ * part X 0 1 + part X 1 1 * part X 1 1 = 1 := by
  rw [h.hpart,← part_mul,← part_mul,← part_mul,h.sq]
  simp [part_one]

theorem Reflect.same_trace {X : D} (h : Reflect X) :
    (part X 0 0 * part X 0 0).trace = (part X 1 1 * part X 1 1).trace := by
  have q := congrArg trace (h.blocks.1.trans h.blocks.2.2.symm)
  rw [trace_add,trace_add,trace_mul_comm (part X 0 1)] at q
  exact add_right_cancel (q.trans (add_comm _ _))

theorem Reflect.commuting {X : D} (h : Reflect X) (he : part X 1 1 = -part X 0 0) :
    part X 0 1 * (part X 0 1)ᴴ = (part X 0 1)ᴴ * part X 0 1 ∧
    part X 0 0 * part X 0 1 = part X 0 1 * part X 0 0 := by
  obtain ⟨a,b,c⟩ := h.blocks
  rw [he,neg_mul_neg,add_comm] at c
  rw [he,mul_neg,← sub_eq_add_neg] at b
  exact ⟨add_left_cancel (a.trans c.symm),sub_eq_zero.mp b⟩

theorem y_balance {A : M} (hs : Aᴴ = A) (ht : A.trace = 0) :
    ∃ m : Circle, ((y m)ᴴ * A * y m) 0 0 = 0 ∧ ((y m)ᴴ * A * y m) 1 1 = 0 := by
  have h (i j : B) : conj (A i j) = A j i := congrArg (fun T : M => T j i) hs
  have ht' : A 1 1 = -A 0 0 := by
    simp [trace,Fin.sum_univ_two] at ht
    linear_combination ht
  obtain ⟨m,hm⟩ := aligned_choice (2*A 0 0) (-(A 0 1 + A 1 0))
    (by rw [map_neg,map_add,map_mul,map_ofNat,h,h,h]; ring)
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul] at hm
  refine ⟨m,?_,?_⟩ <;>
    simp [y,frame,rotY,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,ht']
  · linear_combination (1/2) * hm
  · linear_combination (-1/2) * hm

theorem choose_m {X : D} (h : Reflect X) :
    ∃ m : Circle, let Y := ((1:M) ⊗ₖ y m)ᴴ * X * ((1:M) ⊗ₖ y m)
      (part Y 1 1) 0 0 = -(part Y 0 0) 0 0 ∧ (part Y 1 1) 1 1 = -(part Y 0 0) 1 1 := by
  have ht := h.tr
  rw [part_trace,← trace_add] at ht
  obtain ⟨m,hm,hk⟩ := y_balance (by rw [conjTranspose_add,h.hpart,h.hpart]) ht
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,add_eq_zero_iff_neg_eq] at hm hk
  refine ⟨m,?_⟩
  simp only [part_rotate]
  exact ⟨hm.symm,hk.symm⟩

theorem equal_cross {A C : M} (ha : Aᴴ=A) (hc : Cᴴ=C) (ht : (A*A).trace=(C*C).trace)
    (h₀ : C 0 0 = -A 0 0) (h₁ : C 1 1 = -A 1 1) : ‖A 0 1‖ = ‖-C 0 1‖ := by
  rw [norm_neg]
  apply norm_of_cross
  have ha' : conj (A 0 1) = A 1 0 := congrArg (fun T : M => T 1 0) ha
  have hc' : conj (C 0 1) = C 1 0 := congrArg (fun T : M => T 1 0) hc
  rw [ha',hc']
  simp [trace,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁] at ht
  linear_combination (1/2) * ht

theorem cancel_diagonal {A C : M} (ha : Aᴴ=A) (hc : Cᴴ=C) (ht : (A*A).trace=(C*C).trace)
    (h₀ : C 0 0 = -A 0 0) (h₁ : C 1 1 = -A 1 1) :
    ∃ o : Circle, rotZ o * C * (rotZ o)ᴴ = -((rotZ o)ᴴ * A * rotZ o) := by
  obtain ⟨o,ho⟩ := phase_align (equal_cross ha hc ht h₀ h₁)
  have ho' := congrArg (starRingEnd ℂ) ho
  simp only [map_mul,map_neg,starRingEnd_self_apply,
    show conj (A 0 1) = A 1 0 from congrArg (fun T : M => T 1 0) ha,
    show conj (C 0 1) = C 1 0 from congrArg (fun T : M => T 1 0) hc] at ho'
  refine ⟨o,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z_adjoint,rotZ,Reconstruct.flip,pick,mul_diagonal,diagonal_mul,Complex.star_def,h₀,h₁]
  · ring
  · linear_combination ho
  · linear_combination ho'
  · ring

theorem choose_o {Y : D} (h : Reflect Y) (h₀ : (part Y 1 1) 0 0 = -(part Y 0 0) 0 0)
    (h₁ : (part Y 1 1) 1 1 = -(part Y 0 0) 1 1) :
    ∃ o : Circle, let W := (zz2 o)ᴴ * Y * zz2 o
      part W 1 1 = -part W 0 0 := by
  obtain ⟨o,ho⟩ := cancel_diagonal (h.hpart 0 0) (h.hpart 1 1) h.same_trace h₀ h₁
  exact ⟨o,by simp [blk_zz,part_conj,ho]⟩

def cut (X : D) (k : B) : M := Matrix.of fun i j => X (i,k) (j,k)

theorem cut_adj (X : D) (k : B) : (cut X k)ᴴ = cut Xᴴ k := by
  ext i j; rfl

theorem cut_trace {X : D} (e : part X 1 1 = -part X 0 0) (k : B) :
    (cut X k).trace = 0 := by
  have h := congrArg (fun T : M => T k k) e
  simp only [part,of_apply,neg_apply] at h
  simp [cut,trace,Fin.sum_univ_two,h]

theorem cut_one (k : B) : cut 1 k = 1 := by
  ext i j; simp [cut,one_apply]

theorem cut_H (A C : M) (k : B) : cut (FinalEdge.H A C) k = if k=0 then A else C := by
  ext i j
  fin_cases k <;> simp [cut,FinalEdge.H,pzero,pone]

theorem cut_split {X : D} (e : ∀ i j, clean (part X i j)) :
    X = FinalEdge.H (cut X 0) (cut X 1) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have a : X (i,0) (j,1) = 0 := (e i j).1
  have b : X (i,1) (j,0) = 0 := (e i j).2
  fin_cases k <;> fin_cases l <;> simp [cut,FinalEdge.H,pzero,pone,a,b]

theorem cut_unit {X : D} (h : Reflect X) (e : X = FinalEdge.H (cut X 0) (cut X 1))
    (k : B) : Un (cut X k) := by
  have hx := h.sq
  rw [e,FinalEdge.prod] at hx
  have he := congrArg (fun Y : D => cut Y k) hx
  rw [Un,cut_adj,h.herm]
  fin_cases k <;> simpa [cut_H,cut_one] using he

theorem clean_parts {X : D} (h : Reflect X) (he : part X 1 1 = -part X 0 0)
    (h₀ : clean (part X 0 0)) (h₁ : clean (part X 0 1)) :
    ∀ i j, clean (part X i j) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₁
  · change clean (part X 1 0)
    rw [← h.hpart 0 1]
    simp [clean,h₁.1,h₁.2]
  · change clean (part X 1 1)
    rw [he]
    simp [clean,h₀.1,h₀.2]

theorem clean_to_pair {X : D} (h : Reflect X) (he : part X 1 1 = -part X 0 0)
    (h₀ : clean (part X 0 0)) (h₁ : clean (part X 0 1)) :
    ∃ (H : M) (k : Circle), H ∈ SU B ∧
      X = FinalEdge.H (H * y k * pauliZ * (H * y k)ᴴ)
        (H * (y k)ᴴ * pauliZ * (H * (y k)ᴴ)ᴴ) := by
  have e := cut_split (clean_parts h he h₀ h₁)
  have hc (k : B) : (cut X k)ᴴ = cut X k := by rw [cut_adj,h.herm]
  obtain ⟨H,k,hH,hk,hl⟩ := RightPlane.axis_pair (hc 0) (cut_trace he 0) (cut_unit h e 0)
    (hc 1) (cut_trace he 1) (cut_unit h e 1)
  exact ⟨H,k,hH,by rw [← hk,← hl]; exact e⟩

theorem one_unit : Un (1:M) := by simp [Un]

theorem choose_basis {X : D} (h : Reflect X) (he : part X 1 1 = -part X 0 0) :
    ∃ (r n : Circle) (H : M) (k : Circle), H ∈ SU B ∧
      ((1:M) ⊗ₖ basis r n)ᴴ * X * ((1:M) ⊗ₖ basis r n) =
        FinalEdge.H (H * y k * pauliZ * (H * y k)ᴴ)
          (H * (y k)ᴴ * pauliZ * (H * (y k)ᴴ)ᴴ) := by
  obtain ⟨hc,hd⟩ := h.commuting he
  obtain ⟨r,n,hr,hn⟩ := joint_normal (h.hpart 0 0) hc hd
  refine ⟨r,n,clean_to_pair (h.move (tensor_unit one_unit (basis_unit r n))) ?_ ?_ ?_⟩
  · rw [part_rotate,part_rotate,he,mul_neg,neg_mul]
  · rw [part_rotate]; exact hr
  · rw [part_rotate]; exact hn

theorem fx_spin (k : Circle) : fx * rotZ k * fxᴴ = y k := by
  have e : fx * rotZ k = y k * fx := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [y,frame,rotY,fx,spin,rotZ,pick,Matrix.mul_diagonal,Matrix.mul_apply,
        Fin.sum_univ_two,diagonal_apply,Complex.star_def] <;> ring
  rw [e,Matrix.mul_assoc,(un_of_su su_fx).right,Matrix.mul_one]

theorem y_adj (k : Circle) : (y k)ᴴ = y (Reconstruct.flip k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y,frame,rotY,Reconstruct.flip,spin,Complex.star_def]

theorem sy_pair (k : Circle) : sy k = FinalEdge.H (y k) (y k)ᴴ := by
  rw [sy,FinalEdge.both,FinalEdge.both,FinalEdge.diag,FinalEdge.prod,FinalEdge.prod,
    fx_spin,fx_spin,y_adj]

theorem H_adj (A C : M) : (FinalEdge.H A C)ᴴ = FinalEdge.H Aᴴ Cᴴ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases k <;> fin_cases l <;> simp [FinalEdge.H,pzero,pone]

def ZI := pauliZ ⊗ₖ (1:M)

theorem pair_to_subspace (H : M) (k : Circle) :
    FinalEdge.H (H * y k * pauliZ * (H * y k)ᴴ) (H * (y k)ᴴ * pauliZ * (H * (y k)ᴴ)ᴴ) =
    ((H ⊗ₖ (1:M)) * sy k) * ZI * ((H ⊗ₖ (1:M)) * sy k)ᴴ := by
  rw [ZI,FinalEdge.both,FinalEdge.both,sy_pair,FinalEdge.prod,H_adj,FinalEdge.prod,FinalEdge.prod]

theorem ZI_blocks : ZI = blk 1 (-1) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> simp [ZI,pauliZ,blk,pzero,pone]

theorem ZI_reflect : Reflect ZI := by
  rw [ZI_blocks]
  constructor
  · rw [blk_adj,conjTranspose_neg,conjTranspose_one]
  · rw [blk_mul,neg_mul_neg,Matrix.one_mul,← blk_back,one_kronecker_one]
  · simp [part_trace,part_blk]

theorem blk_of_comm {X : D} (h : ZI * X = X * ZI) :
    ∃ T U : M, X = blk T U := by
  rw [ZI_blocks] at h
  have e := congrArg (fun W : D => part W 0 1) h
  have f := congrArg (fun W : D => part W 1 0) h
  simp [part_mul,part_blk] at e f
  have e' : part X 0 1 = 0 := by
    ext i j
    have q := congrArg (fun W : M => W i j) e
    simp only [neg_apply] at q
    rw [Matrix.zero_apply]
    linear_combination (1/2) * q
  have f' : part X 1 0 = 0 := by
    ext i j
    have q := congrArg (fun W : M => W i j) f
    simp only [neg_apply] at q
    rw [Matrix.zero_apply]
    linear_combination (-1/2) * q
  refine ⟨part X 0 0,part X 1 1,part_ext ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [part_blk,e',f']

theorem intertwine {P Q : D} (hp : Un P) (hq : Un Q) (he : Pᴴ * ZI * P = Q * ZI * Qᴴ) :
    ∃ T U : M, P * Q = blk T U := by
  apply blk_of_comm
  have eq := congrArg (fun W : D => P * W * Q) he
  change P * (Pᴴ * ZI * P) * Q = P * (Q * ZI * Qᴴ) * Q at eq
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.right,Matrix.one_mul,
    Matrix.mul_assoc P (Q * ZI * Qᴴ),Matrix.mul_assoc _ Qᴴ,
    show Qᴴ * Q = 1 from hq,Matrix.mul_one] at eq
  simpa only [Matrix.mul_assoc] using eq

theorem grow (P Q : D) : (P * Q)ᴴ * ZI * (P * Q) = Qᴴ * (Pᴴ * ZI * P) * Q := by
  simp only [conjTranspose_mul,Matrix.mul_assoc]

theorem reflect_word {P : D} (hp : Un P) :
    ∃ (H T U : M) (m o r n k : Circle), H ∈ SU B ∧
      P * ((1:M) ⊗ₖ y m) * zz2 o * ((1:M) ⊗ₖ basis r n) *
        ((H ⊗ₖ (1:M)) * sy k) = blk T U := by
  obtain ⟨m,hm₀,hm₁⟩ := choose_m (ZI_reflect.move hp)
  have hm := tensor_unit one_unit (un_of_su (y_su m))
  have hy := (ZI_reflect.move hp).move hm
  obtain ⟨o,ho⟩ := choose_o hy hm₀ hm₁
  have hz := zz2_unit o
  obtain ⟨r,n,H,k,hh,hk⟩ := choose_basis (hy.move hz) ho
  rw [pair_to_subspace] at hk
  have hp' := ((hp.mul hm).mul hz).mul (tensor_unit one_unit (basis_unit r n))
  have hq := (tensor_unit (un_of_su hh) one_unit).mul (sy_unit k)
  obtain ⟨T,U,he⟩ := intertwine hp' hq (by rw [grow,grow,grow]; exact hk)
  exact ⟨H,T,U,m,o,r,n,k,hh,he⟩

/-- For every target A, construct the seven variables of the positive
branch of (7.15), with d absorbed into the real spectator basis n.
This yields (7.16) without spectral simplicity or nonzero assumptions. -/
theorem transform_exists (A : D) (ha : A ∈ SU P) :
    ∃ (H T U : M) (m o r n k : Circle), H ∈ SU B ∧
      A * transform H m o r n k = (fx ⊗ₖ (1:M)) * blk T U := by
  have hf := tensor_unit (un_of_su su_fx) one_unit
  obtain ⟨H,T,U,m,o,r,n,k,hh,he⟩ := reflect_word ((hf.adj.mul (un_of_su ha)).mul hf)
  refine ⟨H,T,U,m,o,r,n,k,hh,?_⟩
  rw [← he,transform,Matrix.mul_assoc _ (fx ⊗ₖ (1:M)) ((1:M) ⊗ₖ y m),
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    ← Matrix.mul_assoc _ (H ⊗ₖ (1:M)),Matrix.mul_assoc _ ((1:M) ⊗ₖ basis r n) (H ⊗ₖ (1:M)),
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [← Matrix.mul_assoc,hf.right,Matrix.one_mul]
  rfl

end SU8.Sectors
