import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral balance and the physical radical

The CSD supplies the four eigenvalues cos(2θⱼ) of the compression.
The main equivalence below works directly with the two spectral moments,
without choosing eigenvectors and without a simplicity hypothesis.
-/
namespace SU8.Balance
open Real

/-- With zero first moment the third moment factors into three pair sums. -/
theorem cubicFactor (x y z w : ℝ) (hs : x + y + z + w = 0) :
    x^3 + y^3 + z^3 + w^3 = -3 * (x+y) * (x+z) * (y+z) := by
  rw [show w = -(x+y+z) by linarith]
  ring

/-- Odd moments characterize opposite pairs for four ordered real numbers. -/
theorem pairedSpectrum {x y z w : ℝ} (hxy : x ≥ y) (hyz : y ≥ z) (hzw : z ≥ w) :
    (x + y + z + w = 0 ∧ x^3 + y^3 + z^3 + w^3 = 0) ↔
    (x = -w ∧ y = -z) := by
  constructor
  · rintro ⟨hs, hc⟩
    rw [cubicFactor x y z w hs] at hc
    rcases mul_eq_zero.mp hc with ha | ha
    · rcases mul_eq_zero.mp ha with hb | hb
      · rcases mul_eq_zero.mp hb with hz | hz
        · norm_num at hz
        · constructor <;> linarith
      · constructor <;> linarith
    · constructor <;> linarith
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    constructor <;> ring

/-- Complementary CSD angles correspond exactly to opposite double-angle cosines. -/
theorem anglePair {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π/2) :
    a+b = π/2 ↔ cos (2*a) = -cos (2*b) := by
  rw [← Real.cos_pi_sub (2*b)]
  constructor
  · intro h
    rw [show 2*a = π-2*b by linarith]
  · intro h
    have ht : 2*a = π-2*b :=
      Real.injOn_cos (show 2*a ∈ Set.Icc (0:ℝ) π from ⟨by linarith, by linarith⟩)
        (show π-2*b ∈ Set.Icc (0:ℝ) π from ⟨by linarith, by linarith⟩) h
    linarith

/-- Lemma 2.1 in spectral coordinates. Both endpoints and all multiplicities are allowed. -/
theorem balanceIff {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ π/2) :
    (a+d = π/2 ∧ b+c = π/2) ↔
    (cos (2*a) + cos (2*b) + cos (2*c) + cos (2*d) = 0 ∧
      cos (2*a)^3 + cos (2*b)^3 + cos (2*c)^3 + cos (2*d)^3 = 0) := by
  have dec : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ π/2 → cos (2*x) ≥ cos (2*y) := by
    intro x y hx hxy hy
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [anglePair (a := a) (b := d) ha (by linarith) hd,
    anglePair (a := b) (b := c) (by linarith) hbc (by linarith)]
  exact (pairedSpectrum (dec a b ha hab (by linarith))
      (dec b c (by linarith) hbc (by linarith))
      (dec c d (by linarith) hcd hd)).symm

end SU8.Balance
namespace SU8.Balance
open Real

/-- The quantities s and q of (3.3) on the spectrum m,m,n,n. -/
theorem pairedTraceData (m n : ℝ) :
    let s := (m+m+n+n)/2
    s = m+n ∧ s^2/2 - (m^2+m^2+n^2+n^2)/4 = m*n := by
  dsimp
  constructor <;> ring

/-- Scalar multiplier in (3.4) on the m-eigenspace. Swap m,n for the
other eigenspace. The equality case m = n needs no special branch. -/
theorem polarMultiplier {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    (n + √(m*n)) / (√(m*n) * √(m+n+2*√(m*n))) = 1 / √m := by
  have hp := Real.sqrt_pos_of_pos hm
  have hq := Real.sqrt_pos_of_pos hn
  have hs : m + n + 2 * √(m*n) = (√m + √n)^2 := by
    rw [Real.sqrt_mul hm.le, add_sq, Real.sq_sqrt hm.le, Real.sq_sqrt hn.le]
    ring
  rw [hs, Real.sqrt_sq (add_nonneg hp.le hq.le), Real.sqrt_mul hm.le]
  apply (div_eq_div_iff (mul_pos (mul_pos hp hq) (add_pos hp hq)).ne' hp.ne').mpr
  calc
    _ = (√n ^ 2 + √m * √n) * √m := by rw [Real.sq_sqrt hn.le]
    _ = _ := by ring

/-- Physical-branch part of (3.5), including P₀ = P₁ = 0. -/
theorem positiveBranchIff {q : ℝ} (hq : 0 < q) (P₀ P₁ : ℝ) :
    P₀ + √q * P₁ = 0 ↔ P₀^2 - q * P₁^2 = 0 ∧ P₀ * P₁ ≤ 0 := by
  have hf : (P₀ + √q * P₁)*(P₀ - √q * P₁) = P₀^2 - q * P₁^2 := by
    calc
      _ = P₀^2 - (√q)^2 * P₁^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hq.le]
  rw [← hf]
  constructor
  · intro h
    refine ⟨mul_eq_zero.mpr (Or.inl h), ?_⟩
    rw [show P₀ = -(√q * P₁) by linarith, neg_mul, mul_assoc]
    exact neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg q) (mul_self_nonneg P₁))
  · rintro ⟨h, hs⟩
    rcases mul_eq_zero.mp h with ha | hb
    · exact ha
    · by_cases hz : P₁ = 0
      · simp [hz] at hb ⊢
        exact hb
      · rw [sub_eq_zero.mp hb, mul_assoc] at hs
        exact (not_lt.mpr hs (mul_pos (Real.sqrt_pos_of_pos hq)
          (mul_self_pos.mpr hz))).elim

end SU8.Balance
namespace SU8.Balance
open Real Matrix

/-- Matrix form of Lemma 2.1, with only the diagonalization supplied by CSD. -/
theorem balanceMatrixIff {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ π/2)
    (H A B : Matrix (Fin 4) (Fin 4) ℂ) (hinv : B * A = 1)
    (hH : H = A * diagonal ![(cos (2*a) : ℂ), cos (2*b), cos (2*c), cos (2*d)] * B) :
    (a+d = π/2 ∧ b+c = π/2) ↔ (trace H = 0 ∧ trace (H^3) = 0) := by
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    diagonal ![(cos (2*a) : ℂ), cos (2*b), cos (2*c), cos (2*d)]
  change H = A * D * B at hH
  have hp : H^3 = A * D^3 * B := by
    have step : ∀ X Y : Matrix (Fin 4) (Fin 4) ℂ, (A * X * B) * (A * Y * B) =
        A * (X * Y) * B := by
      intro X Y
      rw [← mul_assoc, ← mul_assoc, mul_assoc (A * X) B A, hinv, mul_one, mul_assoc A X Y]
    rw [hH, pow_succ, pow_two, pow_succ D, pow_two D, step, step]
  rw [balanceIff ha hab hbc hcd hd, hp, hH, trace_mul_cycle A D, trace_mul_cycle A (D^3),
    hinv, one_mul, one_mul]
  unfold D
  rw [diagonal_pow, trace_diagonal, trace_diagonal]
  simp [Fin.sum_univ_succ, add_assoc, -Complex.ofReal_cos, ← Complex.ofReal_pow, ← Complex.ofReal_add]

end SU8.Balance
