import SU8.RealColumns
import SU8.FrontTrace
import SU8.MomentPlane

/-! The unsquared polar equation in the finite chart, with its
positive sign. Both evaluations at ±r are kept for the homogeneous
squared equation. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ExactTables SU8.ComplexTables
open SU8.TransferK SU8.RotatedBlocks SU8.RealPlane SU8.PaperTests SU8.RealMarker
open SU8.Compiler
noncomputable section
namespace SU8.FrameValues
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

def upper (v : ExactTables.Vector) (t a : ℝ) := front (entry v t a) (width t:ℂ)
def block (v : ExactTables.Vector) (t a : ℝ) := lower (entry v t a) (width t:ℂ)
def valAt (m : ℕ) (f : Coeff) (t a : ℝ) := along m f (Compiler.chart t) (t*a)

variable {v : ExactTables.Vector} {t r : ℝ} {U : Proxy.M 7} {D : ℝ}

theorem cubic (h : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    ((upper v t a)^3).trace = scale ℂ^3 * (valAt 3 (equations v).b t a:ℂ) := by
  rw [upper,trace_cube h ht,valAt,(RealColumns.readout v _ _).1]
  rfl

theorem opposite (v : ExactTables.Vector) (t a : ℝ) :
    lower (entry v t a) (-(width t:ℂ)) = (block v t a)ᴴ :=
  adjoint_lower v (Complex.conj_ofReal _) (Complex.conj_ofReal _) (Complex.conj_ofReal _)

theorem product (v : ExactTables.Vector) (ht : t ≠ 0) (a : ℝ) :
    valAt 4 (equations v).q t a = Polar.q (block v t a) := by
  apply Complex.ofReal_injective
  rw [valAt,(RealColumns.readout v _ _).2.1]
  exact (params (width_square ht) (opposite v t a)).2

attribute [local irreducible] terms lower Marker.F

theorem marker (ht : t ≠ 0) {a : ℝ} (hr : r^2 = Polar.q (block v t a)) :
    Marker.F RealMarker.axes (Polar.L (block v t a) r) = width t ^ 3 *
      (valAt 36 (equations v).p₀ t a + r*valAt 34 (equations v).p₁ t a) := by
  have e := (RealColumns.readout v (Compiler.chart t) (t*a)).2.2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_mul,
    valAt,valAt,e.1,e.2]
  unfold RealColumns.report
  change (Marker.F RealMarker.axes (Polar.L (block v t a) r):ℂ) = (width t:ℂ)^3 *
    ((RealMarker.report (entry v t a) (square (Compiler.chart t:ℂ))).p₀ + (r:ℂ)*
      (RealMarker.report (entry v t a) (square (Compiler.chart t:ℂ))).p₁)
  unfold block at *
  exact RealMarker.identity (width_square ht) (opposite v t a) hr

theorem signed (ht : 0 < t) {a : ℝ} (hr : r^2 = valAt 4 (equations v).q t a) (hp : 0 < r) :
    Physical.Pass RealMarker.axes (block v t a) ↔
    valAt 36 (equations v).p₀ t a + r*valAt 34 (equations v).p₁ t a = 0 := by
  rw [product v ht.ne'] at hr
  rw [pass_iff _ hr hp,marker ht.ne' hr,mul_eq_zero,or_iff_right]
  unfold width
  positivity

theorem squared (ht : t ≠ 0) {a : ℝ} (hp : 0 < Polar.q (block v t a)) :
    Polar.squared RealMarker.axes (block v t a) = width t^6 *
      valAt 72 (g (equations v)) t a := by
  let r := Real.sqrt (Polar.q (block v t a))
  have e : r^2 = Polar.q (block v t a) := Real.sq_sqrt hp.le
  rw [Polar.branch_product _ _ e,marker ht e,
    marker ht (show (-r)^2 = Polar.q (block v t a) by rw [neg_sq,e])]
  unfold valAt
  rw [marker_value,← show r^2 = along 4 (equations v).q (Compiler.chart t) (t*a) from
    e.trans (product v ht a).symm]
  ring

end SU8.FrameValues
