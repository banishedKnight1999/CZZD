import SU8.SpectralTags

/-! The normalized projected columns are independent of
the auxiliary eigenspace basis, also at repeated eigenvalues. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open scoped Classical
variable {H T U : M4} {c : Vec}

def Agreed (T U : M4) (k : ℕ) := ∀ i : I4, i.val < k → ∀ j, T j i = U j i

theorem Agreed.left (u : Un U) {k : ℕ} (a : Agreed T U k) {i : I4} (b : i.val < k) (j : I4) :
    (Tᴴ*U) i j = (1:M4) i j := by
  rw [← show Uᴴ*U=1 from u]
  simp only [Matrix.mul_apply,conjTranspose_apply,a _ b]

theorem Agreed.right (t : Un T) {k : ℕ} (a : Agreed T U k) {j : I4} (b : j.val < k) (i : I4) :
    (Tᴴ*U) i j = (1:M4) i j := by
  rw [← show Tᴴ*T=1 from t]
  simp only [Matrix.mul_apply,a _ b]

theorem mask_comm {k : I4} (t : Shows H c T) (u : Shows H c U)
    (a : Agreed T U k.val) :
    diagonal (mask c k) * (Tᴴ*U) = (Tᴴ*U)*diagonal (mask c k) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases b : (Tᴴ*U) i j = 0
  · rw [b,zero_mul,mul_zero]
  have e := t.overlap u i j b
  have g : mask c k i = mask c k j := by
    by_cases w : i = j
    · rw [w]
    have r : k ≤ i := by
      by_contra! h
      exact b ((a.left u.1 h j).trans (Matrix.one_apply_ne w))
    have s : k ≤ j := by
      by_contra! h
      exact b ((a.right t.1 h i).trans (Matrix.one_apply_ne w))
    simp [mask,active,r,s,e]
  rw [g,mul_comm]

theorem projector_eq {k : I4} (t : Shows H c T) (u : Shows H c U)
    (a : Agreed T U k.val) : projector T c k = projector U c k := by
  have b : projector T c k * U = U * diagonal (mask c k) := by
    rw [projector,Matrix.mul_assoc,Matrix.mul_assoc,mask_comm t u a,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,t.1.right,Matrix.one_mul]
  conv_rhs => unfold projector
  rw [← b,Matrix.mul_assoc,u.1.right,Matrix.mul_one]

theorem pick_eq {k : I4} (t : Un T) (u : Un U)
    (a : projector T c k = projector U c k) : pick T c k = pick U c k := by
  have same (j : I4) : residual T c k j ≠ 0 ↔ residual U c k j ≠ 0 := by
    rw [← column_ne t,← column_ne u,a]
  apply (pick_unique t).mpr
  obtain ⟨v,w⟩ := pick_spec u c k
  exact ⟨(same _).mpr v,fun i e => not_ne_iff.mp (fun q => (same _).mp q (w i e))⟩

theorem agreed (t : Shows H c T) (u : Shows H c U) (n : ℕ) (h : n ≤ 4) :
    Agreed (ordered T c) (ordered U c) n := by
  induction n with
  | zero => intro i v;omega
  | succ n ih =>
    have b := ih (by omega)
    intro i e j
    by_cases hi : i.val = n
    · subst n
      have m : Agreed (columns T c i.val) (columns U c i.val) i.val := by
        intro k v l
        have g := b k v l
        unfold ordered at g
        rw [unchanged_after T c k k.isLt,unchanged_after U c k k.isLt] at g
        rw [unchanged_after T c k v,unchanged_after U c k v,g]
      have w := projector_eq (k:=i) (t.columns i.val) (u.columns i.val) m
      have r := pick_eq (t.columns i.val).1 (u.columns i.val).1 w
      have f := (gram_schmidt t.1 c i).2.2
      rw [w,r,← (gram_schmidt u.1 c i).2.2] at f
      exact congrFun f j
    exact b i (by omega) j

theorem canonical (t : Shows H c T) (u : Shows H c U) : ordered T c = ordered U c :=
  Matrix.ext fun i j => agreed t u 4 le_rfl j j.isLt i

end SU8.OrderedBasis
