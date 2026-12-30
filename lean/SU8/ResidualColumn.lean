import SU8.UnitColumn

/-! In a sorted eigenspace, the unused basis columns span
the orthogonal complement of the columns already installed.
The first nonzero residual fixes the phase. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open scoped Classical
def active (c : Vec) (k i : I4) := k ≤ i ∧ c i = c k
def residual (T : M4) (c : Vec) (k j : I4) : Vec :=
  fun i => if active c k i then conj (T j i) else 0

def available (T : M4) (c : Vec) (k : I4) :=
  Finset.univ.filter (fun j => residual T c k j ≠ 0)

def pick (T : M4) (c : Vec) (k : I4) :=
  if e : (available T c k).Nonempty then (available T c k).min' e else 0

def candidate (T : M4) (c : Vec) (k : I4) := normed (residual T c k (pick T c k))

variable {T : M4} {c : Vec} {k i j : I4}

theorem at_diagonal (c : Vec) (k : I4) : active c k k := ⟨le_rfl,rfl⟩

theorem has_column (h : Un T) (c : Vec) (k : I4) : (available T c k).Nonempty := by
  by_contra n
  have t (i : I4) : residual T c k i = 0 := by
    by_contra a;exact n ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  have e : (Tᴴ*T) k k = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    have a := congrFun (t j) k
    simp only [residual,if_pos (at_diagonal c k),Pi.zero_apply] at a
    simp [Complex.star_def,a]
  rw [show Tᴴ*T=1 from h,one_apply_eq] at e
  exact one_ne_zero e

theorem pick_spec (h : Un T) (c : Vec) (k : I4) :
    residual T c k (pick T c k) ≠ 0 ∧ ∀ i, i < pick T c k → residual T c k i = 0 := by
  have a := has_column h c k
  rw [pick,dif_pos a]
  refine ⟨(Finset.mem_filter.mp ((available T c k).min'_mem a)).2,?_⟩
  intro i hi
  by_contra e
  exact (not_le.mpr hi) ((available T c k).min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

theorem pick_unique (h : Un T) :
    pick T c k = j ↔ residual T c k j ≠ 0 ∧ ∀ i, i < j → residual T c k i = 0 := by
  constructor
  · rintro rfl;exact pick_spec h _ _
  rintro ⟨u,e⟩
  rcases lt_trichotomy (pick T c k) j with a|a|a
  · exact False.elim ((pick_spec h c k).1 (e _ a))
  · exact a
  exact False.elim (u ((pick_spec h c k).2 _ a))

theorem candidate_unit (h : Un T) (c : Vec) (k : I4) : mass (candidate T c k) = 1 :=
  normed_mass (pick_spec h c k).1

theorem outside (e : ¬active c k i) (T : M4) : candidate T c k i = 0 := by
  simp [candidate,normed,residual,e]

end SU8.OrderedBasis
