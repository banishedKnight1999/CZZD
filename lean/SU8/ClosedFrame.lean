import SU8.FiniteFrame
import SU8.EndpointDet

/-! A physical solution is a common projective zero, also at t = 0
and at input infinity. The projection degree rules out the first
case and the leading-coefficient test rules out the second. -/
open SU8.TransferK SU8.ChartRaw
open Matrix SU8.ExactTables SU8.ComplexTables SU8.RealPlane SU8.PaperTests
open SU8.PolarPolynomial SU8.Compiler SU8.Elimination SU8.EndpointPolynomial
noncomputable section
namespace SU8.FrameValues
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

variable {v : ExactTables.Vector} {t D : ℝ} {U : Proxy.M 7} {z : Option ℝ}

theorem common (hn : Normal v U D) (ht : 0 ≤ t) (hp : passes v U t z) :
    atLine 3 (specialize (stretchRows 3 (equations v).b) t) z = 0 ∧
    atLine 72 (specialize (stretchRows 66 (g (equations v))) t) z = 0 := by
  have hu : Graded.M 1 (diag v U) := Plane.graded (X v) (Z v) (top (blocks U))
    (fun x => (quadratic (blocks U) x).1)
  have hk : Graded.M 1 (off v U) := Plane.graded (X v) (Z v) (low (blocks U))
    (fun x => (quadratic (blocks U) x).2)
  obtain ⟨f,_,hf⟩ := hu.cubic.forms
  obtain ⟨q,_,hq⟩ := hk.q.forms
  obtain ⟨m,_,hm⟩ := (hk.squared RealMarker.axes).forms
  have hqz : 0 < atLine 4 (specialize q t) z := (hq t z) ▸ hp.2.2.2
  have hb : σ D^3 * atLine 3 (specialize f t) z = scale ℝ^3 *
      atLine 3 (specialize (stretchRows 3 (equations v).b) t) z := by
    apply EndpointPolynomial.closure (G:=fun _ => scale ℝ^3) continuous_const _ ht hqz
    intro u h a _
    rw [← hf]
    exact clear_cubic hn h.ne' a
  have hg : σ D^72 * atLine 72 (specialize m t) z = (1+t^2)^6 *
      atLine 72 (specialize (stretchRows 66 (g (equations v))) t) z := by
    apply EndpointPolynomial.closure (G:=fun u => (1+u^2)^6) (by fun_prop) _ ht hqz
    intro u h a hh
    rw [← hm]
    rw [← hq] at hh
    exact clear_marker hn h a hh
  rw [← hf,hp.1,Complex.zero_re,mul_zero] at hb
  rw [← hm,hp.2.1,mul_zero] at hg
  exact ⟨(mul_eq_zero.mp hb.symm).resolve_left (by norm_num [scale]),
    (mul_eq_zero.mp hg.symm).resolve_left (by positivity)⟩

private theorem disjoint {d e : ℕ} (hd : 0 < d) (he : 0 < e) {f g : ℕ → ℝ}
    (h : (syl d e f g).det ≠ 0) (w : Option ℝ)
    (hb : atLine d f w = 0) (hg : atLine e g w = 0) : False :=
  h (Elimination.common_root hd he w hb hg)

attribute [local irreducible] stretchRows equations specialize Elimination.syl
theorem endpoint (h : Line v) (hn : Normal v U D) (x : Selection.S2) :
    ¬ Fits U 0 x := by
  intro hx
  obtain ⟨w,hw⟩ := to_line h hn hx
  obtain ⟨hb,hg⟩ := common hn le_rfl hw
  exact disjoint (by decide : 0 < 3) (by decide : 0 < 72) (EndpointPolynomial.nonzero h hn) w hb hg

theorem affine (h : Line v) (hn : Normal v U D) (ht : 0 < t) :
    (∃ x, Fits U t x) ↔ ∃ a, passes v U t (some a) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨w,hw⟩ := to_line h hn hx
    obtain ⟨hb,hg⟩ := common hn ht.le hw
    have e := EndpointPolynomial.finite_input h hn ht.ne' w hb hg
    cases w with
    | none => exact False.elim (e rfl)
    | some a => exact ⟨a,hw⟩
  · rintro ⟨a,ha⟩
    exact from_line h hn ha

end SU8.FrameValues
