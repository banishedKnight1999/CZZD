import SU8.ExactProjection
import SU8.ExceptionalFiber

/-! Complexification of the exact integer tables commutes with the
Sylvester determinant and with forming the squared marker. -/
open Polynomial SU8.ProxySymbols SU8.ProxyProgram SU8.ExactTables
open SU8.IntegralProjections SU8.AnchorEquations SU8.CoreEquations
open SU8.BranchSeries SU8.BranchResultant SU8.BranchFiber SU8.BranchOrders
open SU8.IntegralTransfer SU8.Weight
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 820000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

abbrev castZ := (algebraMap ℚ ℂ).comp rat
def hom (x : ExactTables.Vector) := castZ.comp (applyAt x)
def lift (x : ExactTables.Vector) (p : A[X]) := p.map (hom x)
def lift₂ (x : ExactTables.Vector) (p : Two A) := p.map (Polynomial.mapRingHom (hom x))

def system (x : ExactTables.Vector) : Exceptional.Data :=
  ⟨lift₂ x symbolic.b, lift₂ x symbolic.q, lift₂ x symbolic.d, lift₂ x inputLength,
    lift₂ x symbolic.p₀,lift₂ x symbolic.p₁⟩

attribute [local irreducible] symbolic vars Elimination.syl BranchResultant.proj

variable (x : ExactTables.Vector)

theorem transfer (p : A[X]) : extC ((input x p).map rat) = lift x p := by
  rw [input,extC,map_map,map_map]
  rfl

theorem project (m : ℕ) (p : Two A) : lift x (ProjectionValues.resultant m p) =
    proj 3 m (system x).b (lift₂ x p) := by
  have e : ProjectionValues.resultant m p = proj 3 m symbolic.b p := by
    rw [proj,ProjectionValues.resultant]
  rw [e,lift]
  exact proj_map (Polynomial.mapRingHom (hom x)) _ _ _ _

theorem square : (system x).marker = lift₂ x (squared (ProxySymbols.raw vars)) := by
  simp only [system,Exceptional.Data.marker,lift₂,squared,
    ← show symbolic = values (ProxySymbols.raw vars) by rw [symbolic],
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul]

theorem p : extC ((tables x).p.map rat) = (system x).Z := by
  change extC ((input x main).map rat) = _
  rw [transfer,main,project,Exceptional.Data.Z,square]

theorem q : extC ((tables x).q.map rat) = (system x).Q := by
  change extC ((input x product).map rat) = _
  rw [transfer,product,project];rfl

theorem e : extC ((tables x).e.map rat) = (system x).E := by
  change extC ((input x difference).map rat) = _
  rw [transfer,difference,project];rfl

theorem r : extC (((tables x).q*(tables x).e).map rat) = (system x).Q * (system x).E := by
  rw [Polynomial.map_mul,extC,Polynomial.map_mul,← q,← e]
  rfl

theorem j : extC ((input x discriminant).map rat) = (system x).J := by
  rw [transfer,discriminant,project,Exceptional.Data.J]
  simp only [system,lift₂,derivative_map]

theorem n : extC ((input x IntegralProjections.length).map rat) = (system x).N := by
  rw [transfer,IntegralProjections.length,project];rfl

theorem leading_term : extC ((input x leading).map rat) = (system x).b.coeff 3 := by
  rw [transfer,leading,system,lift₂,coeff_map];rfl

theorem degrees :
    (system x).b.natDegree ≤ 3 ∧ (system x).q.natDegree ≤ 4 ∧
    (system x).d.natDegree ≤ 4 ∧ (system x).norm.natDegree ≤ 2 ∧
    (system x).marker.natDegree ≤ 72 := by
  rw [square]
  exact ⟨natDegree_map_le.trans (input_degree ProjectionValues.bound.b),
    natDegree_map_le.trans (input_degree ProjectionValues.bound.q),
    natDegree_map_le.trans (input_degree ProjectionValues.bound.d),
    natDegree_map_le.trans (input_degree (length_bound _)),
    natDegree_map_le.trans (input_degree (square_bound _))⟩

end SU8.ComplexTables
