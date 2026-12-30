import SU8.RealContact
import SU8.SimpleColumn
import SU8.ExactBranches

/-! The real projection loses no admissible roots. At a simple real
zero, uniqueness of the common input root makes it real. The two
Gram identities then imply a contradictory double zero. -/
open Polynomial SU8.ExactTables SU8.BranchSeries SU8.BranchFiber
open SU8.BranchOrders SU8.ReducedTransfer SU8.IntegralTransfer
open scoped ComplexConjugate
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D : ℝ}

theorem simple_not_double {p : P} {z : ℂ} (h : p.Separable) :
    ¬ t^2 ∣ along z t p := by
  intro k
  have l := order_le_of_dvd k
  rw [along_order h.ne_zero z PowerSeries.constantCoeff_X,PowerSeries.order_X_pow,
    PowerSeries.order_X,mul_one] at l
  have hh := rootMultiplicity_le_one_of_separable h z
  have ll : 2 ≤ p.rootMultiplicity z := by exact_mod_cast l
  omega

theorem no_real (h : Line v) (hn : Normal v U D) (z : ℝ) :
    eval (z:ℂ) ((system v).Q*(system v).E) ≠ 0 := by
  have g := good h
  have ht : at0 t = 0 := PowerSeries.constantCoeff_X
  have c₀ {x : S} (e : (system v).Lift z t x) :
      value (system v).b z (at0 x) = 0 := by
    rw [← start _ _ ht,e.cubic,map_zero]
  have u {x : ℂ} (hc : value (system v).b z x = 0) :
      value (system v).b z (conj x) = 0 := by
    have b : conj (value (system v).b z x) = value (system v).b z (conj x) :=
      congrArg PolarPolynomial.Terms.b (reflect_system v (x:=x) (Complex.conj_ofReal z))
    rw [← b,hc,map_zero]
  rw [eval_mul,ne_eq,mul_eq_zero]
  rintro (e|e)
  · obtain ⟨x,hx,hq,hd,_⟩ := g.liftQ e ht
    have b := c₀ hx
    have f : value (system v).q z (at0 x) = 0 := by rw [← start _ _ ht,hq]
    have fc : conj (value (system v).q z (at0 x)) = value (system v).q z (conj (at0 x)) :=
      congrArg PolarPolynomial.Terms.q (reflect_system v (x:=at0 x) (Complex.conj_ofReal z))
    rw [f,map_zero] at fc
    have real := SimpleColumn.unique g.cubic g.degreeQ g.simple.of_mul_left (u b) fc.symm b f
    have d := (real_contact hn hx real).1 hq hd
    exact simple_not_double g.simple.of_mul_left (d.trans (contribution g.cubic g.degreeQ hx.cubic))
  · obtain ⟨x,hx,hd,_⟩ := g.liftE e ht
    have b := c₀ hx
    have f : value (system v).d z (at0 x) = 0 := by rw [← start _ _ ht,hd]
    have fc : conj (value (system v).d z (at0 x)) = value (system v).d z (conj (at0 x)) :=
      congrArg PolarPolynomial.Terms.d (reflect_system v (x:=at0 x) (Complex.conj_ofReal z))
    rw [f,map_zero] at fc
    have real := SimpleColumn.unique g.cubic g.degreeD g.simple.of_mul_right (u b) fc.symm b f
    have d := (real_contact hn hx real).2 hd
    exact simple_not_double g.simple.of_mul_right (d.trans (contribution g.cubic g.degreeD hx.cubic))

theorem cast_eval (p : ℚ[X]) (z : ℝ) :
    ((eval z (p.map inc):ℝ):ℂ) = eval (z:ℂ) (extC p) := by
  change Complex.ofRealHom (eval z (p.map inc)) = _
  rw [eval_map,Polynomial.hom_eval₂,extC,eval_map]
  have e : Complex.ofRealHom.comp inc = algebraMap ℚ ℂ := Subsingleton.elim _ _
  rw [e];rfl

theorem orientation (h : Line v) (hn : Normal v U D) :
    PaperTests.OneSign ((tables v).real.Q*(tables v).real.E) := by
  intro z hz
  apply False.elim
  apply no_real h hn z
  rw [← r,← cast_eval,Polynomial.map_mul,Polynomial.map_mul]
  change eval z (((tables v).q.map rat).map inc*((tables v).e.map rat).map inc) = 0 at hz
  rw [hz,Complex.ofReal_zero]

end SU8.ComplexTables
