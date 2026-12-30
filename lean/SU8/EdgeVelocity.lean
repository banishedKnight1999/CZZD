import SU8.EdgeMotion

/-! In either reference frame the velocity of an edge is a
scalar multiple of its Pauli product. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def mask (e : T ≃ T) : Gate := diagonal (fun i => if (e i).1 = (e i).2.1 then 1 else -1)
def edgeRate (x v : Fin 2 → ℝ) := phase v * conj (phase x)

theorem edge_entry (e : T ≃ T) (x v : Fin 2 → ℝ) (h : ∑ i, x i * v i=0) (i : T) :
    diagEntry e (phase v) i * conj (diagEntry e (phase x) i) =
      edgeRate x v * (if (e i).1=(e i).2.1 then 1 else -1) := by
  rw [Fin.sum_univ_two] at h
  unfold diagEntry edgeRate
  split
  · rw [mul_one]
  apply Complex.ext <;> simp [phase] <;> linarith

theorem space_edge (e : T ≃ T) (p : ℕ) (x : Sphere 1) (t : ℝ) :
    (edgePath e p x).space t = edgeRate (route p x t).val (tangent p x t) • mask e := by
  simp only [Path.space,edgePath,phaseEdge,mask,diagonal_conjTranspose,diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,Complex.star_def]
    exact edge_entry e _ _ (tangent_perp p x t) _
  simp [diagonal_apply_ne _ h]

theorem body_edge (e : T ≃ T) (p : ℕ) (x : Sphere 1) (t : ℝ) :
    (edgePath e p x).body t = edgeRate (route p x t).val (tangent p x t) • mask e := by
  rw [← space_edge]
  simp only [Path.body,Path.space,edgePath,phaseEdge,diagonal_conjTranspose,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  exact mul_comm _ _

theorem edge_ends (e : T ≃ T) (p : ℕ) (x : Circle) :
    Follows (edgePath e p (circleEquiv x)) (eval (edge e x))
      (eval (edge e (circleEquiv.symm (decodePoint (digits p (circleEquiv x))))))
      (negative (circleEquiv x)) := by
  constructor
  · simp only [edgePath,start]
    by_cases h : (circleEquiv x).val 0 < 0
    · rw [orient,if_pos h]
      change phaseEdge e (-(circleEquiv x).val) = _
      rw [phaseEdge_neg,eval_edge,Equiv.symm_apply_apply]
      simp [negative,h,flag]
    simp only [orient,if_neg h,eval_edge,Equiv.symm_apply_apply]
    simp [negative,h,flag]
  simp only [edgePath,finish,eval_edge]

end SU8.Rounding
