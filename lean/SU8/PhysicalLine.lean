import SU8.FrameValues

/-! Normalization of a nonzero coordinate vector. A negative change
of scale preserves the signed test because both coefficients have
even degree. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar SU8.Physical
open SU8.TransferK SU8.ExactTables SU8.ComplexTables SU8.RealPlane SU8.ChartRaw
open SU8.Compiler SU8.ParamLine SU8.PaperTests
noncomputable section
namespace SU8.FrameValues
set_option maxHeartbeats 950000
set_option maxRecDepth 11500

theorem pass_scale_ne (E : Triple) (T : M4) {a : ℝ} (ha : a ≠ 0) :
    Pass E ((a:ℂ) • T) ↔ Pass E T := by
  rw [Pass,Pass,squared_smul,P₀_smul,P₁_smul,q_smul,
    mul_mul_mul_comm (a^36) (P₀ E T) (a^34) (P₁ E T)]
  have h₀ : a^72 ≠ 0 := by positivity
  have h₁ : 0 < a^36 * a^34 := by positivity
  have h₂ : 0 < a^4 := by positivity
  have he (z : ℝ) : a^36 * a^34 * z ≤ 0 ↔ z ≤ 0 := by
    rw [← not_lt,mul_pos_iff_of_pos_left h₁,not_lt]
  simp only [mul_eq_zero,h₀,false_or,he,mul_pos_iff_of_pos_left h₂]

def diag (v : ExactTables.Vector) (U : Proxy.M 7) (t : ℝ) (z : Option ℝ) :=
  top (blocks U) t (line v t z)

def off (v : ExactTables.Vector) (U : Proxy.M 7) (t : ℝ) (z : Option ℝ) :=
  low (blocks U) t (line v t z)

def passes (v : ExactTables.Vector) (U : Proxy.M 7) (t : ℝ) (z : Option ℝ) :=
  ((diag v U t z)^3).trace = 0 ∧ Pass RealMarker.axes (off v U t z)

theorem zero_cube (M : M4) {a : ℝ} (ha : a ≠ 0) :
    (((a:ℂ) • M)^3).trace = 0 ↔ (M^3).trace = 0 := by
  rw [smul_pow,trace_smul,smul_eq_mul,mul_eq_zero,or_iff_right]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)

variable {v : ExactTables.Vector} {t s D : ℝ} {U : Proxy.M 7} {z : Option ℝ} {x : S2}

theorem scale_line (hs : s ≠ 0) (e : line v t z = s • x.val) :
    passes v U t z ↔ ((H (blocks U) (x,y t))^3).trace = 0 ∧
      Pass RealMarker.axes (K (blocks U) (x,y t)) := by
  have h : s * (1+t^2) ≠ 0 := mul_ne_zero hs (by positivity)
  rw [passes,diag,off,e,top_scale,low_scale,zero_cube _ h,pass_scale_ne _ _ h]

theorem to_line (h : Line v) (hn : Normal v U D) (hf : Fits U t x) :
    ∃ z : Option ℝ, passes v U t z := by
  obtain ⟨z,s,hs,e⟩ := Plane.parametrize (transverse h) t x ((trace_iff hn t x).mp hf.1.1)
  exact ⟨z,(scale_line (v:=v) (z:=z) (t:=t) (x:=x) hs e).mpr ⟨hf.1.2,hf.2⟩⟩

theorem from_line (h : Line v) (hn : Normal v U D) (hp : passes v U t z) :
    ∃ x, Fits U t x := by
  obtain ⟨x,s,hs,e,he⟩ := Plane.unit_direction (transverse h) t z
  have hf := (scale_line (v:=v) (z:=z) (t:=t) (x:=x) hs.ne' e).mp hp
  exact ⟨x,⟨(trace_iff hn t x).mpr he,hf.1⟩,hf.2⟩

end SU8.FrameValues
