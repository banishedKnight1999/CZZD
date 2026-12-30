import SU8.ColumnUpdate
import SU8.ResidualColumn

/-! Install the normalized residual in its own eigenspace.
All earlier columns and all other eigenspaces are fixed. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open scoped Classical

def update (T : M4) (c : Vec) (k : I4) := reflect k (candidate T c k)

theorem update_unit {T : M4} (h : Un T) (c : Vec) (k : I4) : Un (update T c k) :=
  reflect_unit (candidate_unit h c k) _

theorem untouched {c : Vec} {k i : I4} (e : ¬active c k i) (T : M4) (j : I4) :
    update T c k i j = (1:M4) i j ∧ update T c k j i = (1:M4) j i := by
  have t : i ≠ k := by rintro rfl;exact e (at_diagonal c i)
  exact unchanged _ t (outside e T) j

theorem update_off {c : Vec} {i j : I4} (e : c i ≠ c j) (T : M4) (k : I4) :
    update T c k i j = 0 := by
  have a : i ≠ j := fun u => e (congrArg c u)
  by_cases b : active c k i
  · have u : ¬active c k j := fun t => e (b.2.trans t.2.symm)
    rw [(untouched u T i).2,Matrix.one_apply_ne a]
  rw [(untouched b T j).1,Matrix.one_apply_ne a]

theorem update_comm {c y : Vec} (e : ∀ i j, c i = c j → y i = y j) (T : M4) (k : I4) :
    update T c k * diagonal y = diagonal y * update T c k := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases u : c i = c j
  · rw [e _ _ u,mul_comm]
  rw [update_off u,zero_mul,mul_zero]

theorem keep {c : Vec} {k i : I4} (e : ¬active c k i) (T : M4) (j : I4) :
    (T*update T c k) j i = T j i := by
  calc
    _ = (T*1) j i := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [(untouched e T r).2]
    _ = _ := by rw [Matrix.mul_one]

theorem install {T : M4} (h : Un T) (c : Vec) (k i : I4) :
    (T*update T c k) i k = ∑ r, T i r * candidate T c k r := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [update,reflect_column (candidate_unit h c k)]

end SU8.OrderedBasis
