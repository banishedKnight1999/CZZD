import SU8.Finite
/-! Laurent symmetry reduction (4.9)-(4.10), without adjoining roots. -/
open Polynomial Finset SU8.Elimination SU8.Finite SU8.Marker SU8.Global
noncomputable section
namespace SU8.Univariate

def lucas : ℕ → ℝ[X]
  | 0 => 2
  | 1 => X
  | n+2 => X * lucas (n+1) + lucas n

theorem lucas_degree : ∀ n, (lucas n).natDegree ≤ n
  | 0 => by simp [lucas]
  | 1 => by simp [lucas]
  | n+2 => by
    rw [lucas]
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · have := natDegree_mul_le_of_le (show (X : ℝ[X]).natDegree ≤ 1 by simp) (lucas_degree (n+1))
      omega
    · exact (lucas_degree n).trans (by omega)

theorem lucas_eval {t : ℝ} (ht : t ≠ 0) :
    ∀ n, (lucas n).eval (t-t⁻¹) = t^n + (-t⁻¹)^n
  | 0 => by simp [lucas];ring
  | 1 => by simp [lucas,sub_eq_add_neg]
  | n+2 => by
    rw [lucas,eval_add,eval_mul,eval_X,lucas_eval ht (n+1),lucas_eval ht n]
    have a : t^n * t⁻¹ * t = t^n := by rw [mul_assoc,inv_mul_cancel₀ ht,mul_one]
    have b : (-t⁻¹)^n * t⁻¹ * t = (-t⁻¹)^n := by rw [mul_assoc,inv_mul_cancel₀ ht,mul_one]
    rw [pow_add,pow_add,pow_succ,pow_succ]
    linear_combination -a - b

def piece (m k : ℕ) : ℝ[X] :=
  if m ≤ k then lucas (k-m) else C ((-1:ℝ)^(m-k)) * lucas (m-k)

theorem piece_degree {m k : ℕ} (h : k ≤ 2*m) : (piece m k).natDegree ≤ m := by
  unfold piece
  split
  · exact (lucas_degree _).trans (by omega)
  · exact (natDegree_C_mul_le _ _).trans ((lucas_degree _).trans (by omega))

theorem piece_eval (m k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    t^m * (piece m k).eval (t-t⁻¹) =
      t^k + (-1:ℝ)^m*t^(2*m)*(-t⁻¹)^k := by
  by_cases h : m ≤ k
  · rw [piece,if_pos h,lucas_eval ht,show 2*m=m+m by omega,pow_add,
      show (-t⁻¹)^k=(-t⁻¹)^m*(-t⁻¹)^(k-m) by rw [← pow_add,Nat.add_sub_of_le h],
      show t^k=t^m*t^(k-m) by rw [← pow_add,Nat.add_sub_of_le h]]
    have he : (-1:ℝ)^m * t^m * (-t⁻¹)^m = 1 := by
      rw [← mul_pow,← mul_pow,show -1*t * -t⁻¹ = 1 by field_simp,one_pow]
    linear_combination -t^m*(-t⁻¹)^(k-m) * he
  · rw [piece,if_neg h,eval_mul,eval_C,lucas_eval ht,show 2*m=m+m by omega,pow_add]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    subst m
    rw [Nat.add_sub_cancel_left]
    have he : (-1:ℝ)^k * t^k * (-t⁻¹)^k = 1 := by
      rw [← mul_pow,← mul_pow,show -1*t * -t⁻¹ = 1 by field_simp,one_pow]
    have hf : (-1:ℝ)^j * t^j * (-t⁻¹)^j = 1 := by
      rw [← mul_pow,← mul_pow,show -1*t * -t⁻¹ = 1 by field_simp,one_pow]
    simp only [pow_add]
    linear_combination t^k*hf - (-1:ℝ)^j*t^k*(t^j)^2*he


def fold (m : ℕ) (p : ℝ[X]) :=
  ∑ k ∈ range (2*m+1), C (p.coeff k / 2) * piece m k

theorem fold_degree (m : ℕ) (p : ℝ[X]) : (fold m p).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans (piece_degree (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem fold_identity (m : ℕ) (p : ℝ[X]) (hd : p.natDegree ≤ 2*m) {t : ℝ} (ht : t ≠ 0)
    (hs : p.eval t = (-1:ℝ)^m * t^(2*m) * p.eval (-t⁻¹)) :
    p.eval t = t^m * (fold m p).eval (t-t⁻¹) := by
  calc
    p.eval t = (p.eval t + (-1:ℝ)^m * t^(2*m) * p.eval (-t⁻¹))/2 := by rw [← hs]; ring
    _ = _ := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),eval_eq_sum_range' (Nat.lt_succ_of_le hd),
        Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div,fold,eval_finset_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [eval_mul,eval_C,mul_left_comm (t^m), piece_eval m k ht]
      ring



theorem leading_term {m : ℕ} (p q : ℝ[X]) (h : ∀ t : ℝ, t ≠ 0 →
    p.eval t = t^m * q.eval (t-t⁻¹)) (h0 : p.eval 0 ≠ 0) (hq : q.natDegree ≤ m) :
    q.natDegree = m := by
  by_contra he
  let r := ∑ k ∈ range m, C (q.coeff k) * X^(m-k) * (X^2-1)^k
  have hmr : p = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro t ht'
    have ht := (show (0:ℝ) < t from ht').ne'
    change p.eval t = r.eval t
    rw [h t ht,eval_eq_sum_range' (lt_of_le_of_ne hq he),Finset.mul_sum]
    unfold r
    rw [eval_finset_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm := Nat.le_of_lt (mem_range.mp hk)
    rw [show t^m=t^(m-k)*t^k by rw [← pow_add,Nat.sub_add_cancel hkm]]
    simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
    have hx : t^k * (t-t⁻¹)^k = (t^2-1)^k := by
      rw [← mul_pow,show t*(t-t⁻¹)=t^2-1 by field_simp;ring]
    rw [← hx]
    ring
  apply h0
  rw [hmr]
  unfold r
  rw [eval_finset_sum]
  apply Finset.sum_eq_zero
  intro k hk
  simp [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hk)).ne']

theorem coefficient (t : ℝ) :
    (-1*(t⁻¹)^(2*3))^72 * (1*(t⁻¹)^(2*72)*(-(t⁻¹)^2)^72)^3 = (t⁻¹)^(2*648) := by
  ring


theorem fold_syl {d e m : ℕ} {f g : ℕ → ℝ[X]} (hf : weighted d f) (hg : weighted e g)
    (h : 6*d*e ≤ 2*m) {t : ℝ} (ht : t ≠ 0)
    (hsign : (-1:ℝ)^m = 1)
    (hf' : covariance d (-1) f) (hg' : covariance e 1 g)
    (hc : (-1*(t⁻¹)^(2*d))^e * (1*(t⁻¹)^(2*e)*(-(t⁻¹)^2)^e)^d = (t⁻¹)^(2*m)) :
    (syl d e f g).det.eval t = t^m * (fold m (syl d e f g).det).eval (t-t⁻¹) := by
  refine fold_identity m _ ((projection_degree hf hg).trans h) ht ?_
  have hs := transform _ _ hf' hg' ht
  have hx : t^(2*m)*(t⁻¹)^(2*m) = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ ht,one_pow]
  rw [hsign,one_mul,hs,hc,← mul_assoc,hx,one_mul]

theorem identity {U : M8} {E : Triple} (hu : SU8.Fiber.Un U) (hd : transversal U)
    (D : Forms U E) {t : ℝ} (ht : t ≠ 0) :
    (projection D).eval t = t^648 * (fold 648 (projection D)).eval (t-t⁻¹) := by
  have h1 : covariance 3 (-1) D.f :=
    SU8.Graded.coeff_covariance D.ef (fun _ hy u => (reversal hu hd E hy u).1)
  have h2 : covariance 72 1 D.g :=
    SU8.Graded.coeff_covariance D.eg (fun _ hy u => (reversal hu hd E hy u).2)
  exact fold_syl (m := 648) D.df D.dg (by decide) ht (by norm_num) h1 h2 (coefficient t)

theorem exact_degree {U : M8} {E : Triple} (hu : SU8.Fiber.Un U) (hd : transversal U)
    (D : Forms U E) (h0 : (projection D).eval 0 ≠ 0) :
    (fold 648 (projection D)).natDegree = 648 :=
  leading_term _ _ (fun _ ht => identity hu hd D ht) h0 (fold_degree _ _)

end SU8.Univariate
