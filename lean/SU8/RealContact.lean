import SU8.RealSignals
import SU8.GramContact

/-! A real input line on a real fibre gives a second-order zero
on the corresponding branch. Only the centre needs to be real. -/
open SU8.PolarPolynomial SU8.SpinChart SU8.RotatedBlocks SU8.BranchSeries
open SU8.BranchFiber SU8.PolarFactors SU8.GramContact
open scoped ComplexConjugate
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D z : ℝ} {w x : S}

theorem real_square (hw : at0 w = 0) (z : ℝ) :
    ∃ ω : S, conj (at0 ω) = at0 ω ∧ ω^2 = PolarPolynomial.square (c z+w) := by
  have hz : 0 < z^2+4 := by positivity
  have e : at0 (PolarPolynomial.square (c z+w)) = ((z^2+4 : ℝ):ℂ) := by
    rw [square_map,map_add,hw,add_zero,PowerSeries.constantCoeff_C,PolarPolynomial.square]
    push_cast
    rfl
  obtain ⟨ω,he,hr⟩ := LocalSeries.square
    (a:=(Real.sqrt (z^2+4):ℂ)) (x:=PolarPolynomial.square (c z+w))
    (by rw [e,← Complex.ofReal_pow,Real.sq_sqrt hz.le]) (by rw [e];exact_mod_cast hz.ne')
  exact ⟨ω,by rw [he,Complex.conj_ofReal],hr⟩

attribute [local irreducible] observe terms lower SpinChart.system total pair parts

theorem real_contact (h : Normal v U D) (hv : (system v).Lift z w x)
    (hx : conj (at0 x) = at0 x) :
    let u := curve (system v).q z w x
    let b := curve (system v).d z w x
    (at0 u = 0 → at0 b ≠ 0 → t^2 ∣ u) ∧ (at0 b = 0 → t^2 ∣ b) := by
  let Z := c z+w
  let W := PolarPolynomial.square Z
  let O := seriesSignals v
  let d := parts O Z x
  obtain ⟨ω,hr,he⟩ := real_square hv.centre z
  have ht := chart half_mul he
  have hi : c Complex.I ^ 2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have e : readout (system v) (fun p => curve p z w x) =
      SpinChart.system Z x (c Complex.I) O := by
    have y := (on_curve v z w x).1
    rw [read_series] at y
    exact y
  have hc : (SpinChart.system Z x (c Complex.I) O).b = 0 :=
    (congrArg Terms.b e).symm.trans hv.cubic
  have hb := of_line hi (h.reciprocal.map c) ht he hc
  have ep := e.trans (system_parts Z x _ O)
  have eq : curve (system v).q z w x = pair d W := (congrArg Terms.q ep).trans (terms_q _ _ _ _)
  have ed : curve (system v).d z w x = disc (total d W) (pair d W) :=
    (congrArg Terms.d ep).trans (terms_d _ _ _ _)
  have ha := adjoint_start v (Complex.conj_ofReal z) hv.centre hx hr
  dsimp only
  rw [eq,ed,disc]
  refine ⟨fun hz hn => at_product hb.laws.1 ha hz ?_,at_discriminant hb.laws.1 ha⟩
  rw [map_sub,map_pow,map_mul,hz,mul_zero,sub_zero] at hn
  exact fun hh => hn (by rw [show at0 (total d W) = 0 from hh];norm_num)

end SU8.ComplexTables
