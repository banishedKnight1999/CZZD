import SU8.SignalNorm
import SU8.CurveCoordinates

/-! Reflection of the input coordinate on a real output fibre.
When the line is real the two rotated off-diagonal blocks are
adjoints at the centre of the local expansion. -/
open Matrix SU8.ExactTables SU8.PolarPolynomial SU8.ProxySymbols SU8.SpinChart
open SU8.BranchSeries SU8.BranchFiber SU8.RotatedBlocks
open scoped ComplexConjugate
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option exponentiation.threshold 1100

variable (v : ExactTables.Vector)

theorem reflect_signals :
    SpinChart.change (starRingEnd ℂ) (baseSignals v) = flip (baseSignals v) := by
  have p : (starRingEnd ℂ).mapMatrix (positive v) = negative v := by
    ext i j
    simp only [positive,negative,sample,RingHom.mapMatrix_apply,Matrix.map_apply,variable_at,
      map_mul,map_add,map_pow,map_intCast,Complex.conj_I]
  have n : (starRingEnd ℂ).mapMatrix (negative v) = positive v := by
    rw [← p]
    ext i j
    simp
  rw [baseSignals,signals_map,Complex.conj_I,p,n,signals_flip]

theorem reflect_parts {z x : ℂ} (hz : conj z = z) :
    (parts (baseSignals v) z x).map (starRingEnd ℂ) =
      (parts (baseSignals v) z (conj x)).mirror := by
  rw [parts_map,reflect_signals,hz,parts_flip]

theorem adjoint_lower {z x ω : ℂ} (hz : conj z = z) (hx : conj x = x) (hw : conj ω = ω) :
    lower (parts (baseSignals v) z x) (-ω) =
      (lower (parts (baseSignals v) z x) ω)ᴴ := by
  have h := lower_map (starRingEnd ℂ) (parts (baseSignals v) z x) ω
  rw [reflect_parts v hz,hx,hw,lower_flip] at h
  have e := congrArg Matrix.transpose h
  rw [transpose_transpose] at e
  exact e.symm

theorem adjoint_start {z : ℂ} {w x ω : S} (hz : conj z = z)
    (hw : at0 w = 0) (hx : conj (at0 x) = at0 x) (he : conj (at0 ω) = at0 ω) :
    at0.mapMatrix (lower (parts (seriesSignals v) (c z+w) x) (-ω)) =
      (at0.mapMatrix (lower (parts (seriesSignals v) (c z+w) x) ω))ᴴ := by
  rw [lower_map,lower_map,parts_map,start_signals,map_add,hw,add_zero,PowerSeries.constantCoeff_C,
    map_neg,adjoint_lower v hz hx he]

theorem reflect_system {z x : ℂ} (hz : conj z = z) :
    (readout (system v) (fun p => value p z x)).map (starRingEnd ℂ) =
      readout (system v) (fun p => value p z (conj x)) := by
  have e : coords v (RingHom.id ℂ) Complex.I = baseSignals v := rfl
  rw [(at_value v z x).1,(at_value v z (conj x)).1,e,system_map,reflect_signals,hz,
    Complex.conj_I,system_flip]

end SU8.ComplexTables
