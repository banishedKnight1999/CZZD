import SU8.UnitMotion

/-! An arbitrary controlled ZZ edge is diagonal. Its derivative
has the same entrywise norm in all eight sectors. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def phase (a : Fin 2 → ℝ) : ℂ := ⟨a 0,a 1⟩
def diagEntry (e : T ≃ T) (z : ℂ) (i : T) :=
  if (e i).1=(e i).2.1 then z else conj z
def phaseEdge (e : T ≃ T) (a : Fin 2 → ℝ) : Gate :=
  diagonal (diagEntry e (phase a))

theorem eval_edge (e : T ≃ T) (x : Sphere 1) :
    phaseEdge e x.val = eval (edge e (circleEquiv.symm x)) := (edge_diag e (circleEquiv.symm x)).symm

theorem phaseEdge_unit (e : T ≃ T) (x : Sphere 1) : Un (phaseEdge e x.val) := by
  rw [eval_edge]
  exact unit_of_SU (letter_su _)

theorem phaseEdge_neg (e : T ≃ T) (a : Fin 2 → ℝ) :
    phaseEdge e (-a) = -phaseEdge e a := by
  have r : phase (-a) = -phase a := rfl
  ext i j
  by_cases h : i=j
  · subst j;simp [phaseEdge,diagEntry,r];split <;> rfl
  simp [phaseEdge,diagonal_apply_ne _ h]

theorem phaseEdge_norm (e : T ≃ T) (a : Fin 2 → ℝ) :
    F (phaseEdge e a) ^ 2 = (Fintype.card T:ℝ) * ∑ i, a i ^ 2 := by
  rw [F_sq]
  conv => rhs; rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp only [phaseEdge,diagonal_apply_eq,diagEntry]
    split <;> simp [phase,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_two] <;> ring
  · intro j _ h;simp [phaseEdge,diagonal_apply_ne _ (Ne.symm h)]
  simp

def edgePath (e : T ≃ T) (p : ℕ) (x : Sphere 1) : Path T where
  atTime t := phaseEdge e (route p x t).val
  rate t := phaseEdge e (tangent p x t)
  der t i j := by
    by_cases h : i=j
    · subst j
      simp only [phaseEdge,diagonal_apply_eq,diagEntry]
      split
      · exact complex_der (route_der p x t 0) (route_der p x t 1)
      exact complex_der (route_der p x t 0) (route_der p x t 1).neg
    simp only [phaseEdge,diagonal_apply_ne _ h]
    exact hasDerivAt_const _ _
  unit t := phaseEdge_unit _ _

theorem edge_speed (e : T ≃ T) (p : ℕ) (x : Sphere 1) : Speed p 1 (edgePath e p x) := by
  intro t
  simp only [edgePath,phaseEdge_norm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (tangent_bound p x t) (by positivity)

end SU8.Rounding
