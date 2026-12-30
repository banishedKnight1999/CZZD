import SU8.ShiftSpacing

/-! No test of frequency one through eight can fail twice.
The proof only uses multiplication of the rational circle points. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
theorem power_dist (z : Circle) (k : ℕ) :
    ‖z.val^k-1‖ ≤ (k:ℝ)*‖z.val-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,
      show z.val^k*z.val-1=(z.val^k-1)*z.val+(z.val-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,z.property,mul_one]
    exact add_le_add ih le_rfl

theorem powers_real (s : Scale δ) (i j : Fin 16) {k : ℕ} (h : k ≤ 8) :
    1/2 ≤ ((ratio δ i j).val^k).re := by
  have t : (k:ℝ) ≤ 8 := by exact_mod_cast h
  have b := (power_dist (ratio δ i j) k).trans
    (mul_le_mul t (ratio_small s i j) (norm_nonneg _) (by norm_num))
  have e := (Complex.abs_re_le_norm _).trans b
  rw [Complex.sub_re,Complex.one_re] at e
  linarith [(abs_le.mp e).1,s.2]

theorem powers_im (s : Scale δ) (e : i < j) (k : ℕ) (h : k ≤ 8) :
    0 ≤ ((ratio δ i j).val^k).im ∧
      (1 ≤ k → δ/32 ≤ ((ratio δ i j).val^k).im) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := powers_real s i j (k:=1) (by decide)
    rw [pow_one] at a
    have g := (ih (by omega)).1
    have m := mul_le_mul (powers_real s i j (k:=k) (by omega)) (ratio_large s e)
      (by linarith [s.1]) (by linarith [powers_real s i j (k:=k) (by omega)])
    have b := mul_nonneg g (le_trans (by norm_num) a)
    rw [pow_succ,Complex.mul_im]
    constructor
    · linarith [s.1]
    intro _;linarith

theorem failure_im {x y : Circle} (a : |x.val.im| < δ/128) (b : |y.val.im| < δ/128) :
    (quotient x y).val.im < δ/64 := by
  change (y.val*conj x.val).im < _
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  have w (z : Circle) : |z.val.re| ≤ 1 := (Complex.abs_re_le_norm z.val).trans_eq z.property
  have u : |y.val.re * -x.val.im| ≤ |x.val.im| := by
    rw [abs_mul,abs_neg];exact mul_le_of_le_one_left (abs_nonneg _) (w y)
  have v : |y.val.im * x.val.re| ≤ |y.val.im| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (w x)
  linarith [(abs_le.mp u).2,(abs_le.mp v).2]

end SU8.RegularShift
