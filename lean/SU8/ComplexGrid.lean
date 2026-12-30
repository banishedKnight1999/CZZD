import SU8.BoxCandidates

/-! Accept exactly the points whose scaled residual is below the
chosen threshold. Every accepted point has a nearby root and every
root has an accepted representative. -/
open Polynomial SU8.IsolationDisk
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1000000

def bits (n v m : ℕ) := v + (height n v+4)*n + m*n + 3
def tick (m : ℕ) : ℝ := 1/2^m
def gridAt (n v m : ℕ) (x : G) := point (bits n v m) x
def accepted (n v m : ℕ) (p : ℤ[X]) :=
  (boxes n v (bits n v m) p).filter (keep p (bits n v m) m)

theorem tick_pos (m : ℕ) : 0 < tick m := by unfold tick;positivity

theorem precision_enough (n v m : ℕ) :
    (2:ℝ)^v * (4/2^(bits n v m)*(2^(height n v+4))^n) < tick m ^ n := by
  rw [tick,bits,div_pow,one_pow,← pow_mul,← pow_mul,div_mul_eq_mul_div,← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [pow_add _ (_ + m*n) 3,pow_add _ (_ + _) (m*n),pow_add _ v]
  have h : (0:ℝ) < 2^v * 2^((height n v+4)*n) * 2^(m*n) := by positivity
  linarith

variable {n v m : ℕ} {p : ℤ[X]} {x : G} {z : ℂ}

theorem Data.nearest (d : Data n v p) (hx : x ∈ accepted n v m p) :
    ∃ z, zeroAt p z ∧ dist (gridAt n v m x) z < tick m := by
  exact close d.nonzero (tick_pos _).le ((accepts _ _ _ _).mp (List.mem_filter.mp hx).2)

theorem limit (n v m : ℕ) : (4:ℝ)/2^(bits n v m) ≤ 1 := by
  have e : (2:ℝ)^2 ≤ 2^(bits n v m) := pow_le_pow_right₀ (by norm_num) (by unfold bits;omega)
  exact (div_le_one (by positivity)).mpr (by norm_num at e;exact e)

theorem Data.represent (d : Data n v p) (hz : zeroAt p z) (m : ℕ) :
    ∃ x ∈ accepted n v m p, dist (gridAt n v m x) z < tick m := by
  obtain ⟨x,hx,e⟩ := d.approx hz (bits n v m)
  have hl : 1 ≤ (2:ℝ)^(height n v+4) := one_le_pow₀ (by norm_num)
  have h : ∀ t, zeroAt p t → dist (point (bits n v m) x) t ≤ 2^(height n v+4) := by
    intro t ht
    refine (dist_triangle _ z _).trans ((add_le_add (e.trans (limit _ _ _)) (show _ ≤ 2^(height n v+2)+2^(height n v+2) from ?_)).trans ?_)
    · rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (d.bound hz) (d.bound ht))
    · rw [show height n v+4 = height n v+2+2 from rfl,pow_add _ (height n v+2)]
      have j : 1 ≤ (2:ℝ)^(height n v+2) := one_le_pow₀ (by norm_num)
      linarith
  have hlw := low d.nonzero d.small hz hl h
  rw [d.degree] at hlw
  have lt := lt_of_le_of_lt (hlw.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity))) (precision_enough n v m)
  have hn : 0 < n := by
    by_contra! u
    have q := eq_C_of_natDegree_eq_zero (d.degree.trans (Nat.eq_zero_of_le_zero u))
    have j := d.nonzero
    rw [zeroAt,q,eval₂_C,Int.coe_castRingHom,Int.cast_eq_zero] at hz
    exact j (q.trans (by rw [hz,map_zero]))
  refine ⟨x,List.mem_filter.mpr ⟨hx,(accepts _ _ _ _).mpr ?_⟩,e.trans_lt ?_⟩
  · rwa [d.degree]
  · rw [tick,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    have j : (2:ℝ)^(2+m) < 2^(bits n v m) := by
      apply pow_lt_pow_right₀ (by norm_num)
      have hm : m ≤ m*n := Nat.le_mul_of_pos_right m hn
      unfold bits
      omega
    rw [pow_add] at j
    norm_num at j
    exact j

end SU8.RootIsolation
