import SU8.BasisStep

/-! The update is precisely projection of a standard
basis vector followed by normalization. Its projector omits
the earlier columns, as in Gram--Schmidt. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open scoped Classical

def mask (c : Vec) (k : I4) : Vec := fun i => if active c k i then 1 else 0
def projector (T : M4) (c : Vec) (k : I4) := T * diagonal (mask c k) * Tᴴ

variable {T : M4} {c : Vec} {k i j : I4}

theorem projector_entry (T : M4) (c : Vec) (k i j : I4) :
    projector T c k i j = ∑ r, T i r * residual T c k j r := by
  rw [projector,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_diagonal,mask,residual,Matrix.conjTranspose_apply,Complex.star_def]
  split <;> simp

theorem projector_diag (T : M4) (c : Vec) (k j : I4) :
    projector T c k j j = (mass (residual T c k j):ℂ) := by
  rw [projector_entry,← scalar]
  apply Finset.sum_congr rfl
  intro r _
  unfold residual;split <;> simp

theorem idempotent (h : Un T) (c : Vec) (k : I4) :
    (projector T c k)ᴴ * projector T c k = projector T c k := by
  have a : (diagonal (mask c k))ᴴ * diagonal (mask c k) = diagonal (mask c k) := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    apply congrArg (fun f : Vec => diagonal f)
    funext i
    by_cases e : active c k i <;> simp [mask,e]
  unfold projector
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Tᴴ T,show Tᴴ*T=1 from h,Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _)ᴴ (diagonal _),a]

theorem mass_column (h : Un T) (c : Vec) (k j : I4) :
    mass (fun r => projector T c k r j) = mass (residual T c k j) := by
  apply Complex.ofReal_injective
  rw [← scalar,← projector_diag]
  conv_rhs => rw [← idempotent h c k,Matrix.mul_apply]
  rfl

theorem column_ne (h : Un T) (c : Vec) (k j : I4) :
    (fun r => projector T c k r j) ≠ 0 ↔ residual T c k j ≠ 0 := by
  rw [← not_iff_not,not_ne_iff,not_ne_iff,← mass_zero,← mass_zero (residual T c k j),
    mass_column h]

theorem projected (h : Un T) (c : Vec) (k : I4) :
    let P := projector T c k
    let j := pick T c k
    (fun r => P r j) ≠ 0 ∧
    (∀ l, l < j → (fun r => P r l) = 0) ∧
    (fun r => (T * update T c k) r k) = normed (fun r => P r j) := by
  dsimp only
  obtain ⟨a,b⟩ := pick_spec h c k
  refine ⟨(column_ne h c k _).mpr a,fun l hl => ?_,?_⟩
  · exact not_ne_iff.mp (fun r => (column_ne h c k l).mp r (b l hl))
  funext i
  rw [install h,normed,mass_column h,projector_entry,Finset.sum_div]
  simp only [candidate,normed,mul_div_assoc]

end SU8.OrderedBasis
