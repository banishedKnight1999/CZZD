import SU8.RealStage

/-! Two guard bits beyond the combined magnitude bound suffice
before rounding a product onto the requested dyadic grid. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

theorem product_error {a b a' b' δ M : ℝ} (u : 1 ≤ M) (v : δ ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (e : |a'-a| ≤ δ) (g : |b'-b| ≤ δ) :
    |a'*b'-a*b| ≤ (4*M)*δ := by
  have l : |a'| ≤ M+1 := by
    rw [show a' = a+(a'-a) by ring]
    exact (abs_add_le _ _).trans (add_le_add ha (e.trans v))
  have t := (abs_nonneg _).trans e
  rw [show a'*b'-a*b = a'*(b'-b)+(a'-a)*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have y := mul_le_mul l g (abs_nonneg _) (show 0 ≤ M+1 by linarith)
  have z := mul_le_mul e hb (abs_nonneg _) t
  exact (add_le_add y z).trans (by nlinarith)

theorem Near.prod {a b : ℝ} {u v : ℤ} {k m : ℕ}
    (ha : |a| ≤ 2^m) (hb : |b| ≤ 2^m)
    (h : Near a u (k+m+3)) (g : Near b v (k+m+3)) :
    Near (a*b) (digit (u*v) (k+m+3+(k+m+3)) k) k := by
  apply digit_correct
  rw [Int.cast_mul,pow_add,← div_mul_div_comm]
  have w : tick (k+m+3) ≤ 1 := by
    unfold tick
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  apply (product_error (one_le_pow₀ (by norm_num)) w ha hb h g).trans
  unfold tick
  rw [pow_add _ _ 3,pow_add,pow_succ _ k]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem A.mul (h : A S r) (g : A S s) : A S (fun i x => r i x*s i x) := by
  refine ⟨h.algebraic.mul g.algebraic,fun k e => ?_⟩
  obtain ⟨a,ha,u⟩ := h.algebraic.bound
  obtain ⟨b,hb,v⟩ := g.algebraic.bound
  have y := (e.add (ha.add hb)).add (Linear.const S 3)
  obtain ⟨z,hz,q⟩ := h.dyadic _ y
  obtain ⟨w,hw,l⟩ := g.dyadic _ y
  refine ⟨_,(hz.mul hw).digit (y.add y) e,fun i x => ?_⟩
  exact Near.prod ((u i x).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
    ((v i x).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (q i x) (l i x)

theorem A.pow (h : A S r) (n : ℕ) : A S (fun i x => r i x^n) := by
  induction n with
  | zero => simpa using A.one S
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Near.scaled {a : ℝ} {m : ℤ} {k : ℕ} (h : Near a m k) :
    |(m:ℝ)-2^k*a| ≤ 1 := by
  unfold Near tick at h
  rw [le_div_iff₀ (by positivity)] at h
  have y : |(m:ℝ)/2^k-a| * |(2:ℝ)^k| ≤ 1 := by
    simpa only [abs_of_pos (by positivity : (0:ℝ) < 2^k)] using h
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm a] at y
  exact y

end SU8.Circuit
