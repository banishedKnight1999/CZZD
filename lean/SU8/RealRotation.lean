import SU8.RealPlane
import SU8.RealPolar

/-! Comparison of the half-angle rotation with the physical data.
The common factor σ is independent of both chart variables. -/
open Matrix SU8.SpinChart SU8.PolarPolynomial SU8.ExactTables SU8.ComplexTables
open SU8.TransferK SU8.RotatedBlocks SU8.ChartRaw SU8.Rotation
noncomputable section
namespace SU8.RealPlane
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

def width (t : ℝ) := t+1/t
def σ (D : ℝ) := scale ℝ^2*D^2
def entry (v : ExactTables.Vector) (t b : ℝ) :=
  parts (baseSignals v) (Compiler.chart t) ((t*b:ℝ):ℂ)

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D t : ℝ}

theorem pos (h : 0 < D) : 0 < σ D := by unfold σ scale;positivity

theorem chart_at (ht : t ≠ 0) :
    Chart ((Compiler.chart t:ℝ):ℂ) (width t) t ((1/t:ℝ):ℂ) := by
  refine ⟨Complex.ofReal_add _ _,Complex.ofReal_sub _ _,?_⟩
  rw [← Complex.ofReal_mul,mul_one_div_cancel ht,Complex.ofReal_one]

theorem width_square (ht : t ≠ 0) :
    (width t:ℂ)^2 = PolarPolynomial.square (Compiler.chart t:ℂ) := by
  have e : width t ^ 2 = Compiler.chart t ^ 2 + 4 := by
    unfold width Compiler.chart;field_simp;ring
  rw [← Complex.ofReal_pow,e,PolarPolynomial.square]
  push_cast
  rfl

theorem last (ht : t ≠ 0) :
    lastGate ((1/t:ℝ):ℂ) = ((1/t:ℝ):ℂ) • (ChartRaw.raw t)ᴴ := by
  have he : ((1/t:ℝ):ℂ)*(t:ℂ) = 1 := by rw [← Complex.ofReal_mul,one_div_mul_cancel ht,
    Complex.ofReal_one]
  rw [ChartRaw.raw,local_adj,map_one,map_neg,Complex.conj_ofReal]
  simp only [lastGate,gate,localGate,fromBlocks_smul,smul_smul,mul_one,mul_neg,he]

theorem comparison (h : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    rotated (width t:ℂ) (entry v t a) =
      ((σ D/t:ℝ):ℂ) • data (blocks U) t (line v t (some a)) := by
  rw [entry,parts,(chart_at ht).rotate,← vec_direction v ht,signal h,last ht]
  have hf : RotatedBlocks.first (t:ℂ) = ChartRaw.raw t := rfl
  rw [hf]
  change _ = ((σ D/t:ℝ):ℂ) •
    (ChartRaw.raw t * obsMap (blocks U) (line v t (some a)) * (ChartRaw.raw t)ᴴ)
  rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul]
  congr 1
  simp only [σ,scale,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat,div_eq_mul_inv]
  ring

theorem diagonal (h : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    front (entry v t a) (width t:ℂ) =
      ((σ D/t:ℝ):ℂ) • top (blocks U) t (line v t (some a)) :=
  congrArg Matrix.toBlocks₁₁ (comparison h ht a)

theorem offdiag (h : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    lower (entry v t a) (width t:ℂ) =
      ((σ D/t:ℝ):ℂ) • low (blocks U) t (line v t (some a)) :=
  congrArg Matrix.toBlocks₂₁ (comparison h ht a)

end SU8.RealPlane
