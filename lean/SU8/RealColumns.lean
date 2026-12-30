import SU8.RealProjections
import SU8.RealPolar

/-! Pointwise evaluation of the real coefficient table agrees with
the complexified equations. The degree bounds include the leading
input coefficient used for the projective endpoint. -/
open Polynomial SU8.BranchFiber SU8.ProxySymbols SU8.GaussianPoly SU8.CoreEquations
open SU8.ExactTables SU8.ComplexTables SU8.Weight SU8.PolarPolynomial SU8.PaperTests
open SU8.AnchorEquations SU8.SpinChart SU8.RotatedBlocks
noncomputable section
namespace SU8.RealColumns
set_option maxRecDepth 11500
set_option maxHeartbeats 1100000

variable (v : ExactTables.Vector) (z x : ℝ)

def col (p : Two A) : Coeff := fun i => ((p.coeff i).map (applyAt v)).map (Int.castRingHom ℝ)

theorem lift_col (p : A[X]) :
    ((eval z ((p.map (applyAt v)).map (Int.castRingHom ℝ)):ℝ):ℂ) =
      eval₂RingHom (hom v) (z:ℂ) p := by
  have e : Complex.ofRealHom.comp (Int.castRingHom ℝ) = castZ := Subsingleton.elim _ _
  change Complex.ofRealHom (eval z _) = eval₂ _ _ _
  rw [eval_map,Polynomial.hom_eval₂,e,eval₂_map];rfl

theorem eval_col {m : ℕ} {p : Two A} (hp : p.natDegree ≤ m) :
    (along m (col v p) z x:ℂ) = value (lift₂ v p) z x := by
  have e := at_points v (RingHom.id ℂ) (z:ℂ) (x:ℂ) p
  change value (lift₂ v p) z x = points (hom v) z x p at e
  rw [e,row_point _ _ _ _ hp,along,Elimination.atLine]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Elimination.specialize,
    col,lift_col]

def report := RealMarker.report (parts (baseSignals v) z x) (PolarPolynomial.square (z:ℂ))

theorem report_eq :
    ComplexTables.readout (ComplexTables.system v) (fun p => value p z x) = report v z x := by
  have e := (at_value v z x).1
  have r : coords v (RingHom.id ℂ) Complex.I = baseSignals v := rfl
  rw [r] at e
  exact e.trans rfl

attribute [local irreducible] report terms ProxySymbols.raw vars

theorem readout :
    let a := equations v
    let y := report v z x
    (along 3 a.b z x : ℂ) = y.b ∧ (along 4 a.q z x : ℂ) = y.q ∧
    (along 36 a.p₀ z x : ℂ) = y.p₀ ∧ (along 34 a.p₁ z x : ℂ) = y.p₁ := by
  have e := report_eq v z x
  have h := ProjectionValues.bound
  exact ⟨(eval_col v z x (input_degree h.b)).trans (congrArg Terms.b e),
    (eval_col v z x (input_degree h.q)).trans (congrArg Terms.q e),
    (eval_col v z x (input_degree h.p₀)).trans (congrArg Terms.p₀ e),
    (eval_col v z x (input_degree h.p₁)).trans (congrArg Terms.p₁ e)⟩

theorem weight {m k : ℕ} {p : Two A} (h : (axes A).has (m,k) p) :
    ResultantDegree.weighted m k 1 (col v p) := by
  intro i hi
  exact natDegree_map_le.trans (natDegree_map_le.trans (offset h i hi))

theorem cubic_weight : ResultantDegree.weighted 3 3 1 (equations v).b :=
  weight v ProjectionValues.bound.b

theorem marker_col : PaperTests.g (equations v) = col v (squared (ProxySymbols.raw vars)) := by
  rw [← marker_identity]
  have h := IntegralResidual.change_marker (applyAt v) program.polars
  have k := IntegralResidual.change_marker (Int.castRingHom ℝ) (profile v)
  rw [← prog]
  funext i
  have g : PaperTests.g (equations v) i =
      ((IntegralResidual.marker (profile v)).coeff i).map (Int.castRingHom ℝ) := by
    exact (congrArg (fun p : (ℝ[X])[X] => p.coeff i) k).symm.trans (coeff_map _ _)
  rw [g,col]
  exact congrArg (Polynomial.map (Int.castRingHom ℝ))
    ((congrArg (fun p : (ℤ[X])[X] => p.coeff i) h).symm.trans (coeff_map _ _))

theorem marker_weight : ResultantDegree.weighted 72 66 1 (PaperTests.g (equations v)) := by
  rw [marker_col];exact weight v (square_bound _)

end SU8.RealColumns
