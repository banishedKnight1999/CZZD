import SU8.ExactTables

/-! The same four columns produce both the interpolated numerator
and the sign test. No postulated table or comparison grid is used. -/
open Polynomial SU8.ProxySymbols SU8.ProxyResidue SU8.ProxyProgram
open SU8.IntegralProjections SU8.AnchorEquations SU8.CoreEquations
open SU8.PolynomialProgram SU8.ReducedTransfer SU8.GridInterpolant
open SU8.Reply SU8.PaperTests SU8.IntegralTransfer SU8.Residue
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 430000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1100

variable {x : Vector} {p : ℕ} {R : Input} {U : Proxy.M 7}

attribute [local irreducible] Elimination.syl ProxySymbols.raw vars values
attribute [local irreducible] squared

theorem raw (m : ℕ) (u : Weight.Two A) : ProjectionValues.resultant m u =
    SourceForms.det 3 m AnchorEquations.symbolic.b.coeff u.coeff := by
  unfold ProjectionValues.resultant SourceForms.det
  rfl

theorem prog : program.polars = core (ProxySymbols.raw vars) := rfl

theorem base_col : program.polars.b = AnchorEquations.symbolic.b.coeff := by
  rw [prog,core,symbolic]

theorem row_linear : program.polars.p₁ = AnchorEquations.symbolic.p₁.coeff := by
  rw [prog,core,symbolic]

theorem raw_main : main = SourceForms.det 3 72 program.polars.b
    (IntegralResidual.marker program.polars).coeff := by
  rw [main,raw,base_col,prog,marker_identity]

theorem raw_linear : linear = SourceForms.det 3 34 program.polars.b program.polars.p₁ := by
  rw [linear,raw,base_col,row_linear]

theorem first (x : Vector) :
    input x main = SourceForms.det 3 72 (profile x).b (IntegralResidual.marker (profile x)).coeff := by
  rw [input,raw_main,SourceForms.det_map]
  have hg : Polynomial.map (applyAt x) ∘ (IntegralResidual.marker program.polars).coeff =
      (IntegralResidual.marker (profile x)).coeff := by
    rw [profile,← IntegralResidual.change_marker]
    funext i
    rw [coeff_map];rfl
  rw [hg];rfl

theorem second (x : Vector) :
    input x linear = SourceForms.det 3 34 (profile x).b (profile x).p₁ := by
  rw [input,raw_linear,SourceForms.det_map];rfl

theorem Line.coherent (h : Line x) : Coherent (equations x) (tables x) 1 := by
  have e₀ := h.map leading_map
  have e₁ := h.map linear_map
  refine ⟨one_ne_zero,?_,SourceForms.represents e₀,?_⟩
  · change ((input x main).map rat).map inc = _
    rw [← integer_real,first,map_one,one_mul]
    have hg : Polynomial.map (Int.castRingHom ℝ) ∘ (IntegralResidual.marker (profile x)).coeff =
        PaperTests.g (equations x) := by
      have hm := IntegralResidual.change_marker (Int.castRingHom ℝ) (profile x)
      funext i
      exact (coeff_map _ _).symm.trans (congrArg (fun p : (ℝ[X])[X] => p.coeff i) hm)
    exact SourceForms.project 72 _ _ (equations x).b (PaperTests.g (equations x)) rfl hg
  · rw [second] at e₁
    have e := SourceForms.project 34 (profile x).b (profile x).p₁
      (equations x).b (equations x).p₁ rfl rfl
    exact (congrArg (fun p => Represents p (Residue.Code.L ResidueData.T1).value) e).mp
      (SourceForms.represents e₁)

theorem ready (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Agrees (source p R) ∧ At program (source p R) (vector p R) ∧
    Coherent (equations (vector p R)) (source p R) 1 :=
  ⟨agrees hu h,samples _,(line hu h).coherent⟩

end SU8.ExactTables
