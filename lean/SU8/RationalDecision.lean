import SU8.ResidualWidth
import SU8.Doubling

/-! Interval decisions use rational arithmetic. Each test returns early
when its interval excludes zero, or certifies zero using the root gap. -/
open SU8.BitCost SU8.RootFamily SU8.ResidualWidth Polynomial
namespace SU8.RationalDecision
set_option maxHeartbeats 1200000

def decideAt (a w : ℚ) (h : ℕ) : Option ℤ :=
  if w < a then some 1
  else if a < -w then some (-1)
  else if 2*w*(2^h+1) < 1 then some 0
  else none

def signOf (x : ℝ) (s : ℤ) : Prop :=
  (s = 1 ↔ 0 < x) ∧ (s = -1 ↔ x < 0) ∧ (s = 0 ↔ x = 0)

theorem valid {x : ℝ} {a w : ℚ} {h : ℕ} {l : List ℤ} {s : ℤ}
    (p : presents h l x) (close : |(a:ℝ)-x| ≤ w) (ok : decideAt a w h = some s) :
    signOf x s := by
  obtain ⟨lo,hi⟩ := abs_le.mp close
  unfold decideAt at ok
  split_ifs at ok with hp hn hz
  · have e : (w:ℝ) < a := by exact_mod_cast hp
    have u : 0 < x := by linarith
    cases ok
    norm_num [signOf,u,u.ne',not_lt.mpr u.le]
  · have e : (a:ℝ) < -(w:ℝ) := by exact_mod_cast hn
    have u : x < 0 := by linarith
    cases ok
    norm_num [signOf,u,u.ne,not_lt.mpr u.le]
  · have e : 2*(w:ℝ)*(2^h+1) < 1 := by exact_mod_cast hz
    have hp' : (a:ℝ) ≤ w := by exact_mod_cast le_of_not_gt hp
    have hn' : -(w:ℝ) ≤ a := by exact_mod_cast le_of_not_gt hn
    have ex : |x| ≤ 2*(w:ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
    have u : x = 0 := by
      by_contra hu
      exact not_lt.mpr (root_gap p hu) ((mul_le_mul_of_nonneg_right ex (by positivity)).trans_lt e)
    cases ok
    norm_num [signOf,u]

def width (k v h κ : ℕ) : ℚ := 2^(growth v h k) / 2^κ

def probe (f : ℤ[X]) (a : ℚ) (k v h κ : ℕ) :=
  decideAt (f.eval₂ (Int.castRingHom ℚ) a) (width k v h κ) h

theorem transport (f : ℤ[X]) (a : ℚ) :
    ((f.eval₂ (Int.castRingHom ℚ) a : ℚ) : ℝ) = value f a := by
  rw [value,eval₂_eq_sum_range,eval₂_eq_sum_range]
  simp

theorem sound {f : ℤ[X]} {a : ℚ} {k v h κ : ℕ} {l : List ℤ} {z : ℝ} {s : ℤ}
    (hk : f.natDegree < k) (hs : small f v) (hz : |z| ≤ 2^h+1)
    (hp : presents h l (value f z)) (ha : |(a:ℝ)-z| ≤ 1/2^κ)
    (ok : probe f a k v h κ = some s) : signOf (value f z) s := by
  apply valid hp _ ok
  obtain ⟨hx,hy⟩ := close hz ha
  rw [transport,width]
  push_cast
  exact (propagate hk hs hx hy).trans (by
    simpa only [mul_one_div] using (mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 2^(growth v h k) by positivity)))

def target (k C : ℕ) := k+1+(C+3)*k+C+3

theorem sharp {k C v κ : ℕ} (hv : 1 ≤ v) (hκ : target k C*v ≤ κ) :
    2*width k v (C*v) κ*(2^(C*v)+1) < 1 := by
  have u : growth v (C*v) k + C*v + 3 ≤ κ := by
    apply le_trans _ hκ
    unfold target growth
    have := Nat.le_mul_of_pos_right k hv
    nlinarith
  have e : (1:ℚ) ≤ 2^(C*v) := one_le_pow₀ (by norm_num)
  have h := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) u
  rw [pow_add,pow_add] at h
  rw [width,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
  have a : (0:ℚ) < 2^(growth v (C*v) k) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e a.le]

theorem terminal {k C v κ : ℕ} (hv : 1 ≤ v) (hκ : target k C*v ≤ κ) (f : ℤ[X]) (a : ℚ) :
    ∃ s, probe f a k v (C*v) κ = some s := by
  unfold probe decideAt
  split_ifs with _ _ h
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact (h (sharp hv hκ)).elim

end SU8.RationalDecision
