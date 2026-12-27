import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The determinant marker, (2.4) and (2.5)

The three complex matrices E are arbitrary. In particular one can substitute
the Pauli family of §2. No assumption of unitarity on the argument X is needed.
-/
noncomputable section
namespace SU8.Marker
open Matrix
open scoped ComplexConjugate

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Triple := Fin 3 → M4

/-- Compressed exterior action in the convention of (2.4). -/
def N (E : Triple) (X : M4) : M3 :=
  fun i j => (1 / 4 : ℂ) * trace ((E j)ᴴ * Xᵀ * E i * X)

/-- Entrywise real part of the difference of the two Gram matrices. -/
def gramDiff (A : M3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ((A * Aᴴ - Aᴴ * A) i j).re

/-- Real-valued determinant marker on all complex 4-by-4 matrices. -/
def F (E : Triple) (X : M4) : ℝ := det (gramDiff (N E X))

/-- Cyclicity of trace implements the adjoint on the compressed action. -/
theorem N_adjoint (E : Triple) (X : M4) :
    N E Xᴴ = (N E X)ᴴ := by
  ext i j
  rw [conjTranspose_apply]
  unfold N
  rw [StarMul.star_mul, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose,
    show (Xᵀ)ᴴ = (Xᴴ)ᵀ by rfl]
  rw [show star (1 / 4 : ℂ) = 1 / 4 by norm_num,
    trace_mul_comm Xᴴ, Matrix.mul_assoc (E j)ᴴ]
  exact mul_comm _ _

/-- N is homogeneous of degree two under complex scaling. -/
theorem N_smul (E : Triple) (X : M4) (z : ℂ) :
    N E (z • X) = z^2 • N E X := by
  ext i j
  unfold N
  simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The sign reversal occurs before the real determinant is taken. -/
theorem gramDiff_adjoint (A : M3) :
    gramDiff Aᴴ = -gramDiff A := by
  unfold gramDiff
  rw [conjTranspose_conjTranspose, ← neg_sub]
  ext i j
  simp only [Matrix.neg_apply, Complex.neg_re]

/-- A scalar contributes its squared modulus to the real Gram difference. -/
theorem gramDiff_smul (A : M3) (z : ℂ) :
    gramDiff (z • A) = Complex.normSq z • gramDiff A := by
  unfold gramDiff
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm (star z) z, ← smul_sub, Complex.star_def, Complex.mul_conj]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Degree twelve in real scale, with arbitrary complex phase. -/
theorem F_homogeneous (E : Triple) (X : M4) (z : ℂ) :
    F E (z • X) = ‖z‖^12 * F E X := by
  unfold F
  rw [N_smul, gramDiff_smul, det_smul, Fintype.card_fin,
    map_pow, Complex.normSq_eq_norm_sq]
  ring

/-- The phase law applies to every complex scalar of norm one. -/
theorem F_unit (E : Triple) (X : M4) (z : ℂ) (hz : ‖z‖ = 1) :
    F E (z • X) = F E X := by
  rw [F_homogeneous, hz, one_pow, one_mul]

/-- First identity of (2.5). -/
theorem F_phase (E : Triple) (X : M4) (φ : ℝ) :
    F E (Complex.exp (Complex.I * (φ : ℂ)) • X) = F E X := by
  apply F_unit
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Second identity of (2.5). The odd determinant dimension is essential. -/
theorem F_adjoint (E : Triple) (X : M4) :
    F E Xᴴ = -F E X := by
  unfold F
  rw [N_adjoint, gramDiff_adjoint, det_neg, Fintype.card_fin]
  norm_num


/-- Input reversal and oriented output reversal, allowing arbitrary unit phase. -/
theorem F_reversals (E : Triple) (X : M4) (z : ℂ) (hz : ‖z‖ = 1) :
    F E (z • (-X)) = F E X ∧ F E (z • (-Xᴴ)) = -F E X := by
  have neg (M : M4) : F E (-M) = F E M := by
    simpa using F_unit E M (-1) (by simp)
  rw [F_unit E _ z hz, F_unit E _ z hz, neg, neg, F_adjoint]
  exact ⟨rfl, rfl⟩

section Continuity
variable {Y : Type*} [TopologicalSpace Y]

/-- Continuity in any coordinates in which matrix entries are continuous. -/
theorem N_continuous (E : Triple) (X : Y → M4)
    (hX : ∀ i j, Continuous fun y => X y i j) (i j : Fin 3) :
    Continuous fun y => N E (X y) i j := by
  simp only [N, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine continuous_const.mul (continuous_finset_sum _ fun a _ => ?_)
  refine continuous_finset_sum _ fun b _ => Continuous.mul ?_ (hX _ _)
  refine continuous_finset_sum _ fun c _ => Continuous.mul ?_ continuous_const
  exact continuous_finset_sum _ fun d _ => continuous_const.mul (hX _ _)

/-- The real Gram entries are continuous, with no regularity required of X. -/
theorem gramDiff_continuous (A : Y → M3)
    (hA : ∀ i j, Continuous fun y => A y i j) (i j : Fin 3) :
    Continuous fun y => gramDiff (A y) i j := by
  simp only [gramDiff, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  apply Complex.continuous_re.comp
  apply Continuous.sub
  · exact continuous_finset_sum _ fun k _ => (hA i k).mul (Complex.continuous_conj.comp (hA j k))
  · exact continuous_finset_sum _ fun k _ => (Complex.continuous_conj.comp (hA k i)).mul (hA k j)

/-- Continuity of the marker on every entrywise-continuous matrix family. -/
theorem F_continuous (E : Triple) (X : Y → M4)
    (hX : ∀ i j, Continuous fun y => X y i j) :
    Continuous fun y => F E (X y) := by
  have h := gramDiff_continuous (fun y => N E (X y)) (N_continuous E X hX)
  simp only [F, Matrix.det_apply']
  exact continuous_finset_sum _ fun σ _ =>
    continuous_const.mul (continuous_finset_prod _ fun i _ => h (σ i) i)

end Continuity
end SU8.Marker
