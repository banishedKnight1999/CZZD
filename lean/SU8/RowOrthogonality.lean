import SU8.EdgeVelocity
import SU8.LocalCurves

/-! All pairwise ZZ generators are orthogonal to the local
velocities. The three distinct pair generators are mutually orthogonal. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def supported (e : T ≃ T) := e=e12 ∨ e=e13 ∨ e=e23

def singleSum (x y z : M) : Gate :=
  tensor x 1 1 + ((1:M) ⊗ₖ ((y ⊗ₖ (1:M)) + ((1:M) ⊗ₖ z)))

theorem diagonal_trace (A : Gate) (e : T ≃ T) :
    (Aᴴ * mask e).trace =
      ∑ i, conj (A i i) * (if (e i).1 = (e i).2.1 then 1 else -1) := by
  simp only [mask,Matrix.trace,Matrix.diag_apply,mul_diagonal,
    Matrix.conjTranspose_apply,Complex.star_def]

theorem singles_orth (x y z : M) {e : T ≃ T} (h : supported e) :
    ((singleSum x y z)ᴴ * mask e).trace = 0 := by
  rw [diagonal_trace]
  rcases h with rfl|rfl|rfl <;>
    simp [T,P,B,Fintype.sum_prod_type,Fin.sum_univ_two,singleSum,tensor,e12,e13,e23] <;> ring

theorem edge_orth :
    ((mask e23)ᴴ * mask e13).trace = 0 ∧ ((mask e23)ᴴ * mask e12).trace = 0 ∧
      ((mask e13)ᴴ * mask e12).trace = 0 := by
  rw [diagonal_trace,diagonal_trace,diagonal_trace]
  norm_num [T,P,B,Fintype.sum_prod_type,Fin.sum_univ_two,mask,e12,e13,e23]

theorem body_locals (a b c : Path B) (t : ℝ) :
    (a.kron (b.kron c)).body t = singleSum (a.body t) (b.body t) (c.body t) := by
  rw [Path.body_kron,Path.body_kron,singleSum,tensor,one_kronecker_one]

end SU8.Rounding
