import SU8.IntegralTest

/-! Bound the error of the polynomial residual at a rational centre. -/
open SU8.BitCost SU8.RootFamily Polynomial Finset
noncomputable section
namespace SU8.ResidualWidth
set_option maxHeartbeats 1000000

theorem power_error {x y M : ℝ} (hm : 1 ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) (k : ℕ) :
    |x^k-y^k| ≤ (2*M)^k * |x-y| := by
  have hp : 0 ≤ M := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have b := pow_le_pow_left₀ (abs_nonneg y) (hy.trans (show M ≤ 2*M by linarith)) k
    rw [show x^(k+1)-y^(k+1) = x*(x^k-y^k)+y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    calc
      _ ≤ M * ((2*M)^k*|x-y|) + (2*M)^k*(M*|x-y|) :=
        add_le_add (mul_le_mul hx ih (abs_nonneg _) hp)
          (mul_le_mul b (le_mul_of_one_le_left (abs_nonneg _) hm) (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem size (k : ℕ) : (k : ℝ) ≤ 2^k := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le

def growth (v h k : ℕ) := k+v+(h+3)*k

theorem propagate {f : ℤ[X]} {k v h : ℕ} {x y : ℝ} (hk : f.natDegree < k)
    (hs : small f v) (hx : |x| ≤ 2^(h+2)) (hy : |y| ≤ 2^(h+2)) :
    |value f x - value f y| ≤ 2^(growth v h k) * |x-y| := by
  simp only [value,eval₂_eq_sum_range' _ hk,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have m : (1:ℝ) ≤ 2^(h+2) := one_le_pow₀ (by norm_num)
  let r : ℝ := 2*2^(h+2)
  have r1 : 1 ≤ r := by unfold r;linarith
  have a (i : ℕ) (hi : i ∈ range k) :
      |Int.castRingHom ℝ (f.coeff i) * x ^ i - Int.castRingHom ℝ (f.coeff i) * y ^ i| ≤
        (2:ℝ)^v * (r^k * |x-y|) := by
    rw [← mul_sub,abs_mul]
    have b : |Int.castRingHom ℝ (f.coeff i)| ≤ (2:ℝ)^v := by
      change |(f.coeff i : ℝ)| ≤ _
      exact_mod_cast hs i
    exact mul_le_mul b ((power_error m hx hy i).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r1 (mem_range.mp hi).le) (abs_nonneg _)))
      (abs_nonneg _) (by positivity)
  refine (sum_le_sum a).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have rpos : 0 ≤ r := by linarith
  refine (mul_le_mul_of_nonneg_right (size k) (by positivity :
    (0:ℝ) ≤ 2^v * (r^k * |x-y|))).trans ?_
  rw [growth,pow_add,pow_add,pow_mul,show (2:ℝ)^(h+3)=r from pow_succ' 2 (h+2)]
  exact le_of_eq (by ring)

theorem close {y z : ℝ} {κ h : ℕ} (hz : |z| ≤ 2^h+1)
    (hy : |y-z| ≤ 1/2^κ) : |y| ≤ 2^(h+2) ∧ |z| ≤ 2^(h+2) := by
  have h₁ : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ) ≤ 2^κ := one_le_pow₀ (by norm_num)
  have h₃ := hy.trans (div_le_self (by norm_num) h₂)
  have h₄ := abs_sub_abs_le_abs_sub y z
  rw [pow_add]
  constructor <;> linarith

end SU8.ResidualWidth
