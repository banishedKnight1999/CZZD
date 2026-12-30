import SU8.TransferError

/-! The input cubic is nonzero. Evaluating it at one of the
four coefficient directions isolates the corresponding term. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

structure Data where
  s : Col
  x : Col
  y : Col
  t : Col

def Data.fields (g : Data) := (g.s,g.x,g.y,g.t)
instance dataCoordinates : Coordinates Data where
  check F x := Ok F (fun d => (x d).fields)
  substitute g h := h.pull g

structure Valid (g : Data) : Prop where
  unit : dot g.s g.s = 1
  nonzero : ∀ i, g.s i ≠ 0
  minors : ∀ i j, i ≠ j → minor g.x g.y i j ≠ 0
  common : ∃ κ, ∀ i, 2*g.x i*g.y i = κ
  spectator : dot g.t g.t = 1

def cubic (g : Data) (a b : ℝ) := dot (scalarRow g.t) (cof g.s (rd g.x g.y a b))

variable {g : Data}

theorem term (s d : Col) (i : Fin 4) :
    cof s d i = s i * ∏ j ∈ Finset.univ.erase i, d j := by
  have e : (∏ j ∈ Finset.univ.erase i, d j) = ∏ j : Fin 4, if j=i then 1 else d j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),if_pos rfl,one_mul]
    exact Finset.prod_congr rfl fun j h => (if_neg (Finset.mem_erase.mp h).1).symm
  rw [e]
  fin_cases i <;> simp [cof,Fin.prod_univ_four]

theorem evaluate_direction (g : Data) (i : Fin 4) :
    cubic g (g.x i) (g.y i) =
      scalarRow g.t i * (g.s i * ∏ j ∈ Finset.univ.erase i, minor g.x g.y j i) := by
  have e (j : Fin 4) : rd g.x g.y (g.x i) (g.y i) j = minor g.x g.y j i := by
    unfold rd minor;ring
  rw [cubic,dot,Finset.sum_eq_single i]
  · simp only [term,e]
  · intro k _ h
    rw [term,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ i⟩)
      (by rw [e,minor];ring),mul_zero,mul_zero]
  simp

theorem cubic_nonzero (h : Valid g) : ∃ a b, cubic g a b ≠ 0 := by
  have t : dot (scalarRow g.t) (scalarRow g.t) = 1 := by
    simpa [dot,scalarRow,Fin.sum_univ_four] using h.spectator
  have a : ∃ i, scalarRow g.t i ≠ 0 := by
    by_contra! e
    simp [dot,e] at t
  obtain ⟨i,v⟩ := a
  refine ⟨g.x i,g.y i,?_⟩
  rw [evaluate_direction]
  exact mul_ne_zero v (mul_ne_zero (h.nonzero i)
    (Finset.prod_ne_zero_iff.mpr fun j e => h.minors _ _ (Finset.mem_erase.mp e).1))

end SU8.InputCubic
