import SU8.SeriesBridge
import SU8.FrameCertificate

/-! Appendix C.2 to C.3. Connect the physical basis argument to the
least acceptable root. The projection hypotheses are identities for
each compatible frame; they do not assert that a passing root exists. -/
open Matrix SU8.TransferK SU8.FixedProxy SU8.Selection SU8.Physical SU8.Budget
open SU8.ReducedTransfer SU8.Algorithm SU8.AxisTheorem SU8.Encoding
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Compiler
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

def chart (t : ℝ) := t - 1/t
def parameter (z : ℝ) := (z + Real.sqrt (z^2+4))/2

theorem parameter_positive (z : ℝ) : 0 < parameter z := by
  have h := Real.sq_sqrt (show 0 ≤ z^2+4 by positivity)
  unfold parameter
  nlinarith [Real.sqrt_nonneg (z^2+4)]

theorem inverse_parameter {t : ℝ} (ht : 0 < t) : parameter (chart t) = t := by
  have h : (t - 1/t)^2+4 = (t+1/t)^2 := by field_simp; ring
  rw [parameter,chart,h,Real.sqrt_sq (by positivity)]
  ring

theorem inverse_chart (z : ℝ) : chart (parameter z) = z := by
  have hp := parameter_positive z
  have h := Real.sq_sqrt (show 0 ≤ z^2+4 by positivity)
  rw [chart,sub_eq_iff_eq_add,← sub_eq_iff_eq_add',eq_div_iff hp.ne']
  unfold parameter
  nlinarith

def PhysicalRoot (V : Proxy.M 7) (z : ℝ) := ∃ x : S2, Fits V (parameter z) x

/-- Pointwise conditions still needed from the all-input projection.
No assumption is made about the other branches or their number. -/
structure ProjectionLaw (V : Proxy.M 7) (s : Source) : Prop where
  endpoint : ∀ x, ¬ Fits V 0 x
  numerator : ∀ t x, 0 < t → Fits V t x → s.real.P.eval (chart t) = 0
  denominator_ok : ∀ t x, 0 < t → Fits V t x → (denominator s.real).eval (chart t) ≠ 0

variable {p : ℕ} {R U V : Proxy.M 7} {s : Source}

theorem projected (hV : certified V) (reg : Regular (blocks V)) (law : ProjectionLaw V s) :
    ∃ z : ℝ, s.real.P.eval z = 0 ∧ (denominator s.real).eval z ≠ 0 ∧ PhysicalRoot V z := by
  obtain ⟨t,x,ht,hx,hp⟩ := ParamLine.success (TransferK.unitary hV.1) reg generators
  have e : Fits V t x := ⟨hx,hp⟩
  have pos : 0 < t := lt_of_le_of_ne ht (by rintro rfl; exact law.endpoint x e)
  exact ⟨chart t,law.numerator t x pos e,law.denominator_ok t x pos e,
    x,by rw [inverse_parameter pos];exact e⟩

def First (V : Proxy.M 7) (s : Source) (z : ℝ) :=
  (reduced s.real).eval z = 0 ∧ PhysicalRoot V z ∧
    ∀ y, (reduced s.real).eval y = 0 → PhysicalRoot V y → z ≤ y

theorem First.unique {z y : ℝ} (hz : First V s z) (hy : First V s y) : z = y :=
  le_antisymm (hz.2.2 y hy.1 hy.2.1) (hy.2.2 z hz.1 hz.2.1)

theorem ordered (hp : 1 ≤ p) (hin : ‖R-U‖ ≤ 1/2^(p+37))
    (hV : certified V) (hv : Proxy.frobenius (V-U) < eta p / 4096)
    (reg : Regular (blocks V)) (h : Agrees s) (m : s.branches) (law : ProjectionLaw V s) :
    (reduced s.data).natDegree = 294 ∧ (rootsOf s.real).card ≤ 294 ∧
    ∃ z : ℝ, First V s z ∧ 0 < parameter z ∧ chart (parameter z) = z ∧
      (Polynomial.derivative (reduced s.real)).eval z ≠ 0 ∧
      s.real.A.eval z ≠ 0 ∧ (denominator s.real).eval z ≠ 0 ∧ Rounded p R U V := by
  have o := h.orders m
  obtain ⟨hc,z,hz,⟨x,hx⟩,hs,ha,_,hd,hl⟩ :=
    h.choose o (PhysicalRoot V) (projected hV reg law)
  exact ⟨(h.result o).2.1,hc,z,⟨hz,⟨x,hx⟩,hl⟩,parameter_positive z,inverse_chart z,
    hs,ha,hd,finish hp hin hV hv hx⟩

end SU8.Compiler
