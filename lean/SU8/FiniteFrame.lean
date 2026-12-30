import SU8.PhysicalLine
import SU8.HomogeneousLimit

/-! Clearing the output denominator in the physical cubic and polar
marker. The positive root at a finite point is exactly the unsquared
test in the reduced coordinates. -/
open Matrix SU8.ExactTables SU8.ComplexTables SU8.RealPlane SU8.PaperTests
open SU8.PolarPolynomial SU8.Compiler SU8.Elimination SU8.EndpointPolynomial
noncomputable section
namespace SU8.FrameValues
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

variable {v : ExactTables.Vector} {t D : ℝ} {U : Proxy.M 7} {z : Option ℝ}

theorem diagonal_value (hn : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    upper v t a = ((σ D/t:ℝ):ℂ) • diag v U t (some a) := diagonal hn ht a

theorem off_value (hn : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    block v t a = ((σ D/t:ℝ):ℂ) • off v U t (some a) := offdiag hn ht a

theorem cubic_zero (hn : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    ((diag v U t (some a))^3).trace = 0 ↔ valAt 3 (equations v).b t a = 0 := by
  have hs := div_ne_zero (pos hn.pos).ne' ht
  have hc : scale ℂ^3 ≠ 0 := by norm_num [scale]
  rw [← zero_cube _ hs,← diagonal_value hn ht,cubic hn ht,mul_eq_zero,
    or_iff_right hc,Complex.ofReal_eq_zero]

theorem finite_pass (hn : Normal v U D) (ht : 0 < t) (a : ℝ) :
    passes v U t (some a) ↔ ∃ r : ℝ, 0 < r ∧ valAt 3 (equations v).b t a = 0 ∧
      r^2 = valAt 4 (equations v).q t a ∧
      valAt 36 (equations v).p₀ t a + r*valAt 34 (equations v).p₁ t a = 0 := by
  have hs := div_ne_zero (pos hn.pos).ne' ht.ne'
  rw [passes,cubic_zero hn ht.ne',← pass_scale_ne _ _ hs,← off_value hn ht.ne']
  constructor
  · rintro ⟨hb,hp⟩
    have hq : 0 < valAt 4 (equations v).q t a := (product v ht.ne' a).symm ▸ hp.2.2
    exact ⟨_,Real.sqrt_pos_of_pos hq,hb,Real.sq_sqrt hq.le,
      (signed ht (Real.sq_sqrt hq.le) (Real.sqrt_pos_of_pos hq)).mp hp⟩
  · rintro ⟨r,hr,hb,hq,hp⟩
    exact ⟨hb,(signed ht hq hr).mpr hp⟩

theorem stretch_at {d k : ℕ} {f : Coeff} (h : ResultantDegree.weighted d k 1 f)
    (ht : t ≠ 0) (a : ℝ) :
    atLine d (specialize (stretchRows k f) t) (some a) = t^k * valAt d f t a := by
  rw [← at_line]
  change form d k f t 1 a = _
  rw [finite h ht one_ne_zero,one_pow,one_mul,div_one]
  rfl

theorem clear_cubic (hn : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    (σ D)^3 * ((diag v U t (some a))^3).trace.re = scale ℝ^3 *
      atLine 3 (specialize (stretchRows 3 (equations v).b) t) (some a) := by
  have e := cubic hn ht a
  have hc : scale ℂ = (scale ℝ:ℂ) := by simp [scale]
  rw [diagonal_value hn ht,smul_pow,trace_smul,smul_eq_mul,hc,
    ← Complex.ofReal_pow,← Complex.ofReal_pow] at e
  have he := congrArg Complex.re e
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re,div_pow,div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero 3 ht)] at he
  rw [stretch_at (RealColumns.cubic_weight v) ht,he,mul_assoc,mul_comm _ (t^3)]

private theorem clear_power (ht : t ≠ 0) (s x y : ℝ)
    (h : (s/t)^72*x = width t^6*y) :
    s^72*x = (1+t^2)^6 * (t^66*y) := by
  have e : t*width t = 1+t^2 := by rw [width];field_simp;ring
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 72 ht)] at h
  rw [h,← e,mul_pow]
  ring

theorem clear_marker (hn : Normal v U D) (ht : 0 < t) (a : ℝ)
    (hq : 0 < Polar.q (off v U t (some a))) :
    (σ D)^72 * Polar.squared RealMarker.axes (off v U t (some a)) = (1+t^2)^6 *
      atLine 72 (specialize (stretchRows 66 (g (equations v))) t) (some a) := by
  have hp : 0 < Polar.q (block v t a) := by
    rw [off_value hn ht.ne',Polar.q_smul]
    exact mul_pos (pow_pos (div_pos (pos hn.pos) ht) 4) hq
  have e := squared ht.ne' hp
  rw [off_value hn ht.ne',Polar.squared_smul] at e
  rw [stretch_at (RealColumns.marker_weight v) ht.ne']
  exact clear_power ht.ne' _ _ _ e

end SU8.FrameValues
