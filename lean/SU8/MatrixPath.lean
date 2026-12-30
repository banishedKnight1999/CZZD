import SU8.CodeFactors
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-! An entrywise derivative suffices for the Frobenius
mean-value estimate. The matrix has a fixed finite index set. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
structure Path (ι : Type) [Fintype ι] [DecidableEq ι] where
  atTime : ℝ → SquareOp ι
  rate : ℝ → SquareOp ι
  der : ∀ t i j, HasDerivAt (fun s => atTime s i j) (rate t i j) t
  unit : ∀ t, Un (atTime t)

def entryMatrix (i j : ι) : SquareOp ι :=
  Matrix.of fun k l => if k=i then if l=j then 1 else 0 else 0

theorem by_entries (A : SquareOp ι) :
    ∑ i, ∑ j, A i j • (entryMatrix i j : SquareOp ι) = A := by
  ext i j
  simp [Matrix.sum_apply,entryMatrix]

section
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

theorem Path.derivative (q : Path ι) (t : ℝ) :
    HasDerivAt q.atTime (q.rate t) t := by
  have g (i j : ι) := (q.der t i j).smul_const (entryMatrix i j : SquareOp ι)
  have h := HasDerivAt.sum (u:=Finset.univ)
    (fun i _ => HasDerivAt.sum (u:=Finset.univ) (fun j _ => g i j))
  simpa only [by_entries] using h

theorem Path.distance (q : Path ι) {k : ℝ} (h : ∀ t, F (q.rate t) ^ 2 ≤ k) :
    F (q.atTime 1 - q.atTime 0) ^ 2 ≤ k := by
  have hk : 0 ≤ k := (sq_nonneg _).trans (h 0)
  have t : ‖q.atTime 1 - q.atTime 0‖ ≤ Real.sqrt k := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=q.rate) (fun x _ => (q.derivative x).hasDerivWithinAt) ?_
    intro x _
    rw [← frob_eq]
    exact (Real.le_sqrt (F_nonneg _) hk).mpr (h x)
  rw [frob_eq]
  exact (Real.le_sqrt (norm_nonneg _) hk).mp t
end

end SU8.Rounding
