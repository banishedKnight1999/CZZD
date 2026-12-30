import SU8.CurveValues
import SU8.TwoQuartics
import SU8.PolarReadout

/-! The input and its coefficientwise conjugate give the two
factors of the integral quartic norm. Specialization of the formal
series gives the same off-diagonal blocks at the centre. -/
open Matrix Polynomial SU8.ProxySymbols SU8.ExactTables SU8.BranchSeries SU8.BranchFiber
open SU8.PolarPolynomial SU8.SpinChart SU8.RotatedBlocks SU8.GaussianPoly
open SU8.BranchOrders SU8.IntegralTransfer
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

def positive (v : ExactTables.Vector) := sample (hom v) Complex.I vars
def negative (v : ExactTables.Vector) := sample (hom v) (-Complex.I) vars
def baseSignals (v : ExactTables.Vector) := signals Complex.I (positive v) (negative v)
def seriesSignals (v : ExactTables.Vector) :=
  signals (c Complex.I) (c.mapMatrix (positive v)) (c.mapMatrix (negative v))

attribute [local irreducible] vars

variable (v : ExactTables.Vector)

theorem paired :
    FourthForm.resultant (positive v)*FourthForm.resultant (negative v) =
      extC (((tables v).a*(tables v).b).map rat) := by
  change _ = extC ((input v FourthForm.pair * 1).map rat)
  rw [mul_one,transfer,lift,FourthForm.pair,FourthForm.polynomial,
    FourthForm.norm_map (hom v) Complex.I Complex.I_sq (FourthForm.degree _),
    FourthForm.resultant_map,FourthForm.resultant_map,read_pos,read_pos]
  rfl

theorem read_series : coords v c (c Complex.I) = seriesSignals v := by
  rw [coords,← map_neg,post,post];rfl

theorem start_signals : SpinChart.change at0 (seriesSignals v) = baseSignals v := by
  have e (A : M 8 ℂ) : at0.mapMatrix (c.mapMatrix A) = A := by
    ext i j;exact PowerSeries.constantCoeff_C _
  rw [seriesSignals,signals_map,e,e,PowerSeries.constantCoeff_C,baseSignals]

theorem center_blocks {g z : ℂ} {w x ω : S} (h : Reciprocal (positive v) (negative v) g)
    (hg : g ≠ 0) (hv : (system v).Lift z w x)
    (he : ω^2 = PolarPolynomial.square (c z+w)) (hn : at0 ω ≠ 0)
    (hk : at0 (lower (parts (seriesSignals v) (c z+w) x) ω).det = 0)
    (hj : at0 (lower (parts (seriesSignals v) (c z+w) x) (-ω)).det = 0) :
    BlockProducts (eval z (FourthForm.resultant (positive v))) ∧
    BlockProducts (eval z (FourthForm.resultant (negative v))) := by
  have ez : at0 (c z+w) = z := by
    rw [map_add,hv.centre,add_zero,PowerSeries.constantCoeff_C]
  have hw := congrArg at0 he
  rw [map_pow,square_map,ez] at hw
  rw [RingHom.map_det,lower_map,parts_map,start_signals,ez] at hk hj
  rw [map_neg] at hj
  have hx := hv.length
  have hc := congrArg at0 hv.cubic
  rw [map_zero] at hc
  rw [start _ _ hv.centre] at hc hx
  obtain ⟨eb,el⟩ := at_value v z (at0 x)
  rw [el] at hx
  have ec := (congrArg Terms.b eb).symm.trans hc
  exact RotatedBlocks.both Complex.I_sq h hg hw hn hx ec hk hj

end SU8.ComplexTables
