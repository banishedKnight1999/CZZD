import SU8.CodeWord

/-! Exact arithmetic in the compensated decoder. The verifier can clear
the denominators in its squared comparison before taking any decision. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Encoding

def QR (x : ℝ) := ∃ a : ℚ, (a : ℝ) = x
def QC (z : ℂ) := QR z.re ∧ QR z.im

variable {x y : ℝ} {z w : ℂ}
theorem QR.zero : QR 0 := ⟨0,by simp⟩
theorem QR.one : QR 1 := ⟨1,by simp⟩
theorem QR.two : QR 2 := ⟨2,by norm_num⟩
theorem QR.ofInt (m : ℤ) : QR m := ⟨m,by simp⟩
theorem QR.ofNat (m : ℕ) : QR m := ⟨m,by simp⟩
theorem QR.neg (h : QR x) : QR (-x) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨-a,by simp⟩
theorem QR.add (h : QR x) (g : QR y) : QR (x+y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a+b,by simp⟩
theorem QR.sub (h : QR x) (g : QR y) : QR (x-y) := by rw [sub_eq_add_neg];exact h.add g.neg
theorem QR.mul (h : QR x) (g : QR y) : QR (x*y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a*b,by simp⟩
theorem QR.div (h : QR x) (g : QR y) : QR (x/y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨a/b,by simp⟩
theorem QR.pow (h : QR x) (n : ℕ) : QR (x^n) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a^n,by simp⟩
theorem QR.sum {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, QR (f i)) : QR (∑ i, f i) := by
  unfold QR at h
  choose a ha using h
  exact ⟨∑ i, a i,by simp [ha]⟩

theorem QC.zero : QC 0 := ⟨QR.zero,QR.zero⟩
theorem QC.one : QC 1 := ⟨QR.one,QR.zero⟩
theorem QC.imag : QC Complex.I := ⟨QR.zero,QR.one⟩
theorem QC.real (h : QR x) : QC (x:ℂ) := ⟨h,QR.zero⟩
theorem QC.neg (h : QC z) : QC (-z) := ⟨h.1.neg,h.2.neg⟩
theorem QC.conjugate (h : QC z) : QC (conj z) := ⟨h.1,h.2.neg⟩
theorem QC.mul (h : QC z) (g : QC w) : QC (z*w) :=
  ⟨(h.1.mul g.1).sub (h.2.mul g.2),(h.1.mul g.2).add (h.2.mul g.1)⟩
theorem QC.sub (h : QC z) (g : QC w) : QC (z-w) := ⟨h.1.sub g.1,h.2.sub g.2⟩
theorem QC.sum {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, QC (f i)) : QC (∑ i, f i) := by
  rw [QC,Complex.re_sum,Complex.im_sum]
  exact ⟨QR.sum _ (fun i => (h i).1),QR.sum _ (fun i => (h i).2)⟩

def QMat {ι : Type} (A : Matrix ι ι ℂ) := ∀ i j, QC (A i j)

variable {ι κ : Type} {A B' : Matrix ι ι ℂ} {C : Matrix κ κ ℂ}
theorem QMat.neg (a : QMat A) : QMat (-A) := fun i j => (a i j).neg
theorem QMat.mul [Fintype ι] (a : QMat A) (b : QMat B') : QMat (A*B') :=
  fun i j => QC.sum _ (fun k => (a i k).mul (b k j))
theorem QMat.tensor (a : QMat A) (c : QMat C) : QMat (A ⊗ₖ C) :=
  fun i j => (a i.1 j.1).mul (c i.2 j.2)
theorem QMat.diag [DecidableEq ι] {f : ι → ℂ} (h : ∀ i, QC (f i)) : QMat (diagonal f) := by
  intro i j; rw [diagonal_apply]; split; exact h i;exact QC.zero
theorem QMat.one [DecidableEq ι] : QMat (1 : Matrix ι ι ℂ) := by
  intro i j; rw [Matrix.one_apply]; split; exact QC.one;exact QC.zero
theorem qspin (h : QC z) (g : QC w) : QMat (spin z w) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h
  · exact g
  · exact g.conjugate.neg
  · exact h.conjugate

theorem rational_coord {p d : ℕ} (a : Block p d) (i : Fin (d+1)) :
    QR ((decodePoint a).val i) := by
  have t (j : Fin d) : QR (scaled a j) :=
    (QR.ofInt _).div ((QR.two.pow _).sub QR.one)
  have u : QR (norm2 (scaled a)) := QR.sum _ (fun j => (t j).pow 2)
  cases i using Fin.cases with
  | zero => exact (QR.one.sub u).div (QR.one.add u)
  | succ j => exact (QR.two.mul (t j)).div (QR.one.add u)

variable {p : ℕ}
theorem q_full (a : Block p 3) : QMat (frame (D3 a)) :=
  qspin ⟨rational_coord a 0,rational_coord a 3⟩ ⟨rational_coord a 2,rational_coord a 1⟩
theorem q_red (a : Block p 2) : QMat (zeroZ (D2 a)) := by
  rw [z_eq]
  exact qspin (QC.real (rational_coord a 0)) ⟨rational_coord a 2,rational_coord a 1⟩
theorem q_circle (a : Block p 1) : QC (D1 a).val :=
  ⟨rational_coord a 0,rational_coord a 1⟩
theorem q_y (a : Block p 1) : QMat (Y (D1 a)) := by
  rw [y_eq]
  exact qspin (QC.real (rational_coord a 0)) (QC.real (rational_coord a 1))
theorem q_z (a : Block p 1) : QMat (rotZ (D1 a)) := by
  apply QMat.diag;intro i
  rw [pick];split;exact q_circle a;exact (q_circle a).conjugate
theorem q_edge (e : T ≃ T) (a : Block p 1) : QMat (eval (edge e (D1 a))) := by
  rw [edge_diag]; apply QMat.diag;intro i
  split;exact q_circle a;exact (q_circle a).conjugate
theorem q_middle : QMat middleG := by
  have h := QR.one.div QR.two
  unfold middleG quat
  apply qspin
  · constructor <;> norm_num <;> exact h
  · constructor <;> norm_num <;> simpa using h.neg
theorem q_fixed : QMat fixedC := by
  apply QMat.diag; intro i
  split; exact QC.one
  split; exact QC.imag.neg;exact QC.imag

end SU8.Encoding
