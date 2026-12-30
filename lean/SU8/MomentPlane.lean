import SU8.RealPlane

/-! The trace of the first diagonal block cuts out exactly the
input plane, including the coordinate output t = 0. -/
open Matrix SU8.SpinChart SU8.PolarPolynomial SU8.ExactTables SU8.ComplexTables
open SU8.TransferK SU8.Plane SU8.RotatedBlocks SU8.ChartRaw SU8.Rotation SU8.ParamLine
noncomputable section
namespace SU8.RealPlane
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D : ℝ}

theorem sum_moment (O : Signals ℂ) (x : SpinChart.Vec ℂ) (t : ℂ) :
    let o := combine O x
    (∑ j, x j * (2*t*tx O j + (1-t^2)*tz O j)) =
      PolarPolynomial.half ℂ^3 * (2*t*(o.b+o.c).trace + (1-t^2)*(o.a-o.d).trace) := by
  simp only [combine,tx,tz,trace_add,trace_sub,trace_sum,trace_smul,smul_eq_mul,Fin.sum_univ_three]
  ring

theorem block_signal (h : Normal v U D) (x : Plane.V) :
    let o := combine (baseSignals v) (vec x)
    let A := obsMap (blocks U) x
    o.a = (D:ℂ)^2 • A.toBlocks₁₁ ∧ o.b = (D:ℂ)^2 • A.toBlocks₁₂ ∧
    o.c = (D:ℂ)^2 • A.toBlocks₂₁ ∧ o.d = (D:ℂ)^2 • A.toBlocks₂₂ := by
  have e := signal h x
  rw [SpinChart.join,← fromBlocks_toBlocks (obsMap (blocks U) x),
    fromBlocks_smul,fromBlocks_inj] at e
  exact e

theorem moment (h : Normal v U D) (x : Plane.V) (t : ℝ) :
    ((∑ j, x j * tau (X v) (Z v) t j : ℝ):ℂ) =
      (2*PolarPolynomial.half ℂ^3*(D:ℂ)^2) * (top (blocks U) t x).trace := by
  have e : ((∑ j, x j * tau (X v) (Z v) t j : ℝ):ℂ) =
      ∑ j, vec x j * (2*(t:ℂ)*tx (baseSignals v) j+(1-(t:ℂ)^2)*tz (baseSignals v) j) := by
    rw [← reX,← reZ]
    simp only [tau,Pi.add_apply,Pi.smul_apply,vec,smul_eq_mul,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
  obtain ⟨ha,hb,hc,hd⟩ := block_signal h x
  rw [e,sum_moment]
  rw [ha,hb,hc,hd,(explicit _ _ _).1]
  simp only [trace_add,trace_smul,trace_sub,smul_eq_mul,trace_signal h.full]
  ring

theorem trace_iff (h : Normal v U D) (t : ℝ) (x : Selection.S2) :
    (H (blocks U) (x,y t)).trace = 0 ↔ ∑ j, x.val j * tau (X v) (Z v) t j = 0 := by
  have k := moment h x.val t
  have e := top_scale (blocks U) x t 1
  rw [one_smul,one_mul] at e
  rw [e,trace_smul,smul_eq_mul] at k
  have d : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
  have ht : ((1+t^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← Complex.ofReal_eq_zero,k,mul_eq_zero,or_iff_right
    (show 2*PolarPolynomial.half ℂ^3*(D:ℂ)^2 ≠ 0 by norm_num [PolarPolynomial.half,d]),
    mul_eq_zero,or_iff_right ht]

end SU8.RealPlane
