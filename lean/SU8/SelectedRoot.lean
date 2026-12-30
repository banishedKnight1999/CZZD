import SU8.DecisionStage
import SU8.ActualPolynomials

/-! A signed digit of the selected real root, from the 128 input
rationals alone. Neither a polynomial nor a choice of root is input. -/
open SU8.BitNetwork SU8.Reply SU8.ProxyProgram
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000

open Polynomial SU8.PolynomialProgram SU8.GridInterpolant
open SU8.ExactTables
attribute [local irreducible] program source

open SU8.IsolationDisk SU8.Compiler SU8.Refinement

def chosen : Val problem8 Disk := fun i x =>
  pickDisk (projected i x) (residual i x) 294 (working i) (k program)
    (ProxyProgram.precision program)

theorem chosen_disk : Produced problem8 projected 294 working chosen := by
  apply projected_poly.selected residual_poly working_linear 294 (k program)
    (ProxyProgram.precision program) (fun i => positive_height (prec i))
  intro i x
  obtain ⟨U,hu,h⟩ := x.property.2
  exact (input_data hu h).order

theorem chosen_spec (i : problem8.Shape) (x : problem8.In i) :
    ∃ z : ℝ, Accurate (chosen i x).centre z ∧ First (ProxyProgram.V (prec i) (sourceIn i x))
      (source (prec i) (sourceIn i x)) z ∧ 0 < parameter z ∧ chart (parameter z) = z := by
  obtain ⟨U,hu,h⟩ := x.property.2
  obtain ⟨_,z,t,f,a,b,c,d⟩ := primitive_selection hu h
  have w : (chosen i x).centre = t :=
    pickDisk_eq (p:=projected i x) (q:=residual i x) (n:=294) (v:=working i)
      (r:=k program) (C:=ProxyProgram.precision program) f
  exact ⟨z,w.symm ▸ a,b,c,d⟩

def coordinate (l : problem8.Shape → ℕ) : Val problem8 ℤ := fun i x =>
  ((chosen i x).centre (l i)*2^(l i)).num

theorem numerator (x : ℤ) (m : ℕ) : (((x:ℚ)/2^m)*2^m).num = x := by
  rw [div_mul_cancel₀ _ (by positivity)];simp

theorem coordinate_cost {l : problem8.Shape → ℕ} (d : Linear problem8 l) :
    Z problem8 (coordinate l) := by
  obtain ⟨u,g,e⟩ := chosen_disk
  apply (projected_poly.digits working_linear g d 294).congr
  intro i x
  rw [coordinate,e,RootIsolation.disk]
  exact (numerator _ _).symm

theorem coordinate_eq (l : problem8.Shape → ℕ) (i : problem8.Shape) (x : problem8.In i) :
    (coordinate l i x : ℚ)/2^(l i) = (chosen i x).centre (l i) := by
  obtain ⟨u,_,e⟩ := chosen_disk
  simp only [coordinate,e,RootIsolation.disk,IntegerProbe.stream,numerator]

theorem ordered_cost {l : problem8.Shape → ℕ} (d : Linear problem8 l) :
    ∃ A e, ∀ i : Sizes, ∃ t,
      Run (inputWires i) (BitCost.fast A e (i.1+i.2.val)) t ∧
      Feeds t (signed (S:=problem8) (coordinate l) i) ∧
      ∀ x : Sample i, ∃ z : ℝ, First (ProxyProgram.V (prec i) x.val)
          (source (prec i) x.val) z ∧
        |(((coordinate l i x:ℚ)/2^(l i):ℚ):ℝ) - z| ≤ 1/2^(l i) := by
  obtain ⟨f,⟨A,e,w⟩,b⟩ := after_rounding (coordinate_cost d).build
  refine ⟨A,e,fun i => ?_⟩
  obtain ⟨t,h,v⟩ := b i _ (Feeds.refl _)
  refine ⟨t,h.pad (w _ (original.pos i)),v,fun x => ?_⟩
  obtain ⟨z,a,p,_⟩ := chosen_spec i x
  refine ⟨z,p,?_⟩
  rw [coordinate_eq];exact a _

end SU8.Circuit
