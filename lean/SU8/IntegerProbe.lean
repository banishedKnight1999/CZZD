import SU8.Refinement

/-! Evaluate the adaptive sign test using three integer comparisons.
No rational simplification is needed for dyadic centres. -/
open SU8.ResidualWidth SU8.RationalDecision Polynomial Finset
namespace SU8.IntegerProbe
set_option maxHeartbeats 1200000

def scaleEval (f : ℤ[X]) (k : ℕ) (n d : ℤ) :=
  ∑ i ∈ range k, f.coeff i * n^i * d^(k-i)

theorem eval_exact {f : ℤ[X]} {k : ℕ} (hk : f.natDegree < k) (n : ℤ) {d : ℤ} (hd : 0 < d) :
    (scaleEval f k n d:ℚ) = eval₂ (Int.castRingHom ℚ) ((n:ℚ)/d) f * (d:ℚ)^k := by
  have ht : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [scaleEval,Int.cast_sum,eval₂_eq_sum_range' _ hk,sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  have t := (mem_range.mp hi).le
  simp only [Int.cast_mul,Int.cast_pow,Int.coe_castRingHom,div_pow]
  rw [show (d:ℚ)^k = (d:ℚ)^i * (d:ℚ)^(k-i) by rw [← pow_add,Nat.add_sub_of_le t]]
  field_simp
  ring

def branch (a b c : ℤ) : Option ℤ :=
  if 0 < a then some 1 else if b < 0 then some (-1) else if 0 < c then some 0 else none

def test (f : ℤ[X]) (k v h κ : ℕ) (n : ℤ) :=
  let d : ℤ := 2^κ
  let w : ℤ := 2^(growth v h k)
  let y := scaleEval f k n d * d
  branch (y-w*d^k) (y+w*d^k) (d-2*w*(2^h+1))

theorem compare (a w d b : ℤ) (h : ℕ) (hd : 0 < d) (hb : 0 < b) :
    branch (a*d-w*b) (a*d+w*b) (d-2*w*(2^h+1)) =
      decideAt ((a:ℚ)/b) ((w:ℚ)/d) h := by
  have u : (0:ℚ) < d := by exact_mod_cast hd
  have t : (0:ℚ) < b := by exact_mod_cast hb
  have p : (w:ℚ)/d < (a:ℚ)/b ↔ 0 < a*d-w*b := by
    rw [div_lt_div_iff₀ u t,sub_pos]
    norm_cast
  have m : (a:ℚ)/b < -((w:ℚ)/d) ↔ a*d+w*b < 0 := by
    rw [← neg_div,div_lt_div_iff₀ t u,neg_mul,← zero_sub ((w:ℚ)*b),lt_sub_iff_add_lt]
    norm_cast
  have z : 2*((w:ℚ)/d)*(2^h+1) < 1 ↔ 0 < d-2*w*(2^h+1) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ u,one_mul,sub_pos]
    norm_cast
  simp only [branch,decideAt,p,m,z]

theorem matches_probe {f : ℤ[X]} {k : ℕ} (hk : f.natDegree < k) (v h κ : ℕ) (n : ℤ) :
    test f k v h κ n = probe f ((n:ℚ)/2^κ) k v h κ := by
  unfold test probe width
  dsimp only
  rw [compare _ _ _ _ _ (by positivity) (by positivity),
      eval_exact hk _ (by positivity)]
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

end SU8.IntegerProbe
