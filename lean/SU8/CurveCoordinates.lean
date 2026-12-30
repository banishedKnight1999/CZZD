import SU8.CurveQuartics
import SU8.SeriesReduction

/-! Construction of the coordinates used in the multiplicity
proof from a reciprocal pair, with no branch hypotheses. -/
open Matrix Polynomial SU8.ExactTables SU8.BranchSeries SU8.BranchFiber
open SU8.PolarPolynomial SU8.SpinChart SU8.RotatedBlocks SU8.PolarFactors
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1100

variable {v : ExactTables.Vector} {g : ℂ}

theorem test_observe (i : S) (K J : M 4 S) (s ρ : S) :
    test i K J s ρ = observe (c (1/2)) i K J s ρ := rfl

theorem system_parts (z x i : S) (O : Signals S) :
    SpinChart.system z x i O =
      terms (PolarPolynomial.square z) (generators i) (generators (-i)) (parts O z x) := rfl

theorem terms_q (W : S) (U V : Family S) (d : Split S) :
    (terms W U V d).q = pair d W := rfl

theorem terms_d (W : S) (U V : Family S) (d : Split S) :
    (terms W U V d).d = disc (total d W) (pair d W) := rfl

attribute [local irreducible] observe terms lower SpinChart.system total pair parts

theorem system_test {ω z x i ρ : S} {O : Signals S}
    (he : ω^2 = PolarPolynomial.square z)
    (hr : ρ^2 = pair (parts O z x) (PolarPolynomial.square z)) :
    test i (lower (parts O z x) ω) (lower (parts O z x) (-ω))
        (total (parts O z x) (PolarPolynomial.square z)) ρ =
      (ω*scale S^4)^3 * ((SpinChart.system z x i O).p₀ + ρ*(SpinChart.system z x i O).p₁) := by
  rw [test_observe,system_parts]
  have f := read_polar half_mul he i hr
  dsimp only at f
  exact f

theorem coordinates (h : Reciprocal (positive v) (negative v) g) (hg : g ≠ 0) :
    (system v).Coordinates (FourthForm.resultant (positive v)) (FourthForm.resultant (negative v)) := by
  intro z w x hv hq hd
  let Z := c z+w
  let W := PolarPolynomial.square Z
  let O := seriesSignals v
  let d := parts O Z x
  have hw : at0 W ≠ 0 := by
    dsimp only [W,Z]
    rw [square_map,map_add,PowerSeries.constantCoeff_C,hv.centre,add_zero]
    exact hv.weight
  obtain ⟨ω,hn,he⟩ := LocalSeries.square_unit hw
  have ht := chart half_mul he
  have hi : c Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have e : readout (system v) (fun p => curve p z w x) =
      SpinChart.system Z x (c Complex.I) O := by
    have y := (on_curve v z w x).1
    rw [read_series] at y
    exact y
  have hc : (SpinChart.system Z x (c Complex.I) O).b = 0 :=
    (congrArg Terms.b e).symm.trans hv.cubic
  have hb := of_line hi (h.map c) ht he hc
  have ep := e.trans (system_parts Z x _ O)
  have eq : curve (system v).q z w x = pair d W := (congrArg Terms.q ep).trans (terms_q _ _ _ _)
  have ed : curve (system v).d z w x = disc (total d W) (pair d W) :=
    (congrArg Terms.d ep).trans (terms_d _ _ _ _)
  rw [eq] at hq
  rw [ed] at hd
  refine ⟨lower d ω,lower d (-ω),total d W,c Complex.I,(ω*scale S^4)^3,⟨ω,he,rfl⟩,hi,
    unit_factor hn,?_,?_,?_,fun _ => center_blocks v h hg hv he hn⟩
  · rw [eq];exact as_sheet hb hq hd
  · rw [eq,ed,disc]
  · intro ρ hr
    rw [eq] at hr
    have f := system_test (O:=O) (z:=Z) (x:=x) (i:=c Complex.I) he hr
    have e₀ := congrArg Terms.p₀ e
    have e₁ := congrArg Terms.p₁ e
    change curve (system v).p₀ z w x = _ at e₀
    change curve (system v).p₁ z w x = _ at e₁
    rw [Exceptional.Data.factor,e₀,e₁]
    exact f

end SU8.ComplexTables
