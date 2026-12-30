import SU8.CodeMetric
import SU8.Proxy
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The verifier uses the operator norm for the promised input bound
and computes its Frobenius test from the 128 scalar coordinates. -/
open Matrix SU8.Budget Finset
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Encoding

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℂ

theorem op_le_F {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ F A := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (F_nonneg A)
  intro x
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ x)‖ ≤ _
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,F,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
  have h := norm_sum_le (Finset.univ : Finset ι) (fun j => A i j * x j)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun j => ‖A i j‖) (fun j => ‖x j‖))

def evenRound (x : ℝ) : ℤ :=
  if x < (⌊x⌋ : ℝ) + 1/2 ∨ x = (⌊x⌋ : ℝ) + 1/2 ∧ Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋+1

theorem even_error (x : ℝ) : |(evenRound x : ℝ)-x| ≤ 1/2 := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  rw [abs_le]; unfold evenRound
  split
  · rename_i h; rcases h with h|⟨h,_⟩ <;> constructor <;> linarith
  · rename_i h; push_cast
    have g := le_of_not_gt (fun e => h (Or.inl e))
    constructor <;> linarith

def inputGrid (p : ℕ) (R : Mat8) : Mat8 := Matrix.of fun i j =>
  ⟨(evenRound (grid p*(R i j).re):ℝ)/grid p, (evenRound (grid p*(R i j).im):ℝ)/grid p⟩

theorem rounded_F (p : ℕ) (R : Mat8) : F (inputGrid p R - R) ≤ 6 / grid p := by
  have hp := grid_pos p
  have part (x : ℝ) :
      ((evenRound (grid p*x):ℝ)/grid p - x)^2 ≤ (1/(2*grid p))^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < 1 / (2 * grid p)),div_sub' hp.ne',
        abs_div, abs_of_pos hp]
    have h := even_error (grid p*x)
    exact (div_le_div_of_nonneg_right h hp.le).trans_eq (by ring)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 8, ∑ _j : Fin 8, 2 * (1/(2*grid p))^2 := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      rw [Complex.sq_norm,Complex.normSq_apply,← sq,← sq,two_mul]
      exact add_le_add (part _) (part _)
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_ofNat]
      convert (div_le_div_of_nonneg_right (by norm_num : (32:ℝ) ≤ 36) (sq_nonneg (grid p))) using 1 <;> ring

theorem input_budget (p : ℕ) (R U : Mat8) (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    ‖inputGrid p R - U‖ ≤ 134 / grid p ∧ F (inputGrid p R - U) ≤ 1030 / grid p := by
  have e : 1 / (2:ℝ)^(p+37) = 128 / grid p := by
    unfold grid;rw [pow_add,pow_add];ring
  rw [e] at h
  have q := rounded_F p R
  have hh : F (R-U) ≤ 8*‖R-U‖ := Proxy.frob_op (n:=7) _ rfl
  have t : ‖inputGrid p R-U‖ ≤ ‖inputGrid p R-R‖ + ‖R-U‖ := by
    simpa using norm_add_le (inputGrid p R-R) (R-U)
  constructor
  · apply t.trans
    exact (add_le_add ((op_le_F _).trans q) h).trans_eq (by ring)
  · apply (F_tri _ R _).trans
    exact (add_le_add q (hh.trans (mul_le_mul_of_nonneg_left h (by norm_num)))).trans_eq (by ring)

def bound (p : ℕ) (R W : Mat8) := certificate p (F (W - inputGrid p R) ^ 2)

theorem verifier (p : ℕ) (R U W : Mat8) (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    ‖W-U‖ ≤ bound p R W ∧ bound p R W <
      F (W-U) + 1170/grid p + 1/scale p := by
  obtain ⟨lo,hi⟩ := ceiling_bounds p (F (W-inputGrid p R)^2)
  rw [Real.sqrt_sq (F_nonneg _)] at lo hi
  obtain ⟨a,b⟩ := input_budget p R U h
  have hp := grid_pos p
  constructor
  · apply le_trans _ lo
    calc
      _ ≤ ‖W-inputGrid p R‖ + ‖inputGrid p R-U‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (W-inputGrid p R) (inputGrid p R-U)
      _ ≤ _ := add_le_add (op_le_F _) (a.trans (div_le_div_of_nonneg_right (by norm_num) hp.le))
  · have ft := F_tri W U (inputGrid p R)
    rw [← neg_sub (inputGrid p R) U,F_neg] at ft
    apply hi.trans_le
    have hn := ft.trans (add_le_add_left b _)
    exact (add_le_add_right (add_le_add_right hn (1/scale p)) (140/grid p)).trans_eq (by ring)

end SU8.Encoding
