import SU8.RealRotation
import SU8.ResultantDegree

/-! Substitute z = t - 1/t and c = t b/a while retaining the
homogeneous input coordinates. Clearing the known degrees gives
polynomials that evaluate at t = 0 or a = 0 without division. -/
open Polynomial Finset SU8.Elimination SU8.PaperTests
noncomputable section
namespace SU8.EndpointPolynomial
set_option maxHeartbeats 1050000
set_option maxRecDepth 11500

def stretch (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range (m+1), C (p.coeff i) * (X^2-1)^i * X^(m-i)

def stretchRows (k : ℕ) (f : Coeff) : Coeff := fun j => stretch (k+j) (f j)

def form (d k : ℕ) (f : Coeff) (t a b : ℝ) :=
  ∑ j ∈ range (d+1), eval t (stretchRows k f j) * b^j * a^(d-j)

variable {m d k : ℕ} {p : ℝ[X]} {t a : ℝ} {f : Coeff}

theorem stretch_at (hp : p.natDegree ≤ m) (ht : t ≠ 0) :
    eval t (stretch m p) = t^m * eval (Compiler.chart t) p := by
  rw [stretch,eval_finset_sum,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : t*Compiler.chart t = t^2-1 := by unfold Compiler.chart;field_simp;ring
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_one,← h,mul_pow]
  conv_rhs => rw [← Nat.add_sub_of_le he,pow_add]
  ring

theorem stretch_zero (m : ℕ) (p : ℝ[X]) : eval 0 (stretch m p) = p.coeff m * (-1)^m := by
  rw [stretch,eval_finset_sum,sum_eq_single m]
  · simp
  · intro i hi he
    have h : m-i ≠ 0 := by have := mem_range.mp hi;omega
    simp [zero_pow h]
  · simp

theorem rows_at (h : ResultantDegree.weighted d k 1 f) (ht : t ≠ 0) {j : ℕ} (hj : j ≤ d) :
    specialize (stretchRows k f) t j =
      t^k * t^j * specialize f (Compiler.chart t) j := by
  have hd := h j hj
  rw [one_mul] at hd
  rw [specialize,stretchRows,stretch_at hd ht,pow_add,specialize]

theorem finite (h : ResultantDegree.weighted d k 1 f) (ht : t ≠ 0) (ha : a ≠ 0) (b : ℝ) :
    form d k f t a b = a^d * t^k * along d f (Compiler.chart t) (t*(b/a)) := by
  rw [form,along,atLine,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  change specialize (stretchRows k f) t j * _ * _ = _
  rw [rows_at h ht le,mul_pow,div_pow]
  have e : a^(d-j)*a^j = a^d := by rw [← pow_add,Nat.sub_add_cancel le]
  conv_rhs => rw [← e]
  field_simp
  ring

theorem at_line (d k : ℕ) (f : Coeff) (t : ℝ) (z : Option ℝ) :
    form d k f t (z.elim 0 (fun _ => 1)) (z.getD 1) =
      atLine d (specialize (stretchRows k f) t) z := by
  cases z with
  | some x => simp [form,atLine,specialize]
  | none =>
    change form d k f t 0 1 = eval t (stretchRows k f d)
    rw [form,sum_eq_single d]
    · simp
    · intro j hj he
      have h : d-j ≠ 0 := by have := mem_range.mp hj;omega
      simp [zero_pow h]
    · simp

end SU8.EndpointPolynomial
