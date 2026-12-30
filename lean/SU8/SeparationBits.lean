import SU8.SpectrumHeight

/-! Sufficient absolute precision for pairwise disjoint disks. The
constant depends only on the degree. -/
open Polynomial SU8.BitCost SU8.IsolationDisk SU8.RootFamily
noncomputable section
namespace SU8.SpectrumHeight
set_option maxHeartbeats 900000

def exponent (n : ℕ) := (distances n).choose
def precision (n v : ℕ) := exponent n * v + n + 8

theorem linear (n : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    precision n v ≤ (exponent n + n + 8) * v := by
  unfold precision
  nlinarith

theorem gap {d : ℝ} {h : ℕ} {l : List ℤ}
    (hd : 0 < d) (hp : presents h l (d^2)) : 1 ≤ d * 2^(h+1) := by
  have ht : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  by_cases e : d ≤ 1
  · have r := root_gap hp (by positivity)
    rw [abs_of_pos (by positivity : 0 < d^2)] at r
    exact r.trans (mul_le_mul (by nlinarith) (by linarith) (by positivity) hd.le)
  · exact one_le_mul_of_one_le_of_one_le (le_of_not_ge e)
      (by linarith)

theorem radius (n h : ℕ) {d : ℝ} (hd : 1 ≤ d * 2^(h+1)) :
    64*(n:ℝ)*(1 / 2^(h+n+8)) < d := by
  have e : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(h+n+8)),
    show h+n+8 = h+1+(n+7) by omega,pow_add,← mul_assoc]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (by positivity) hd)
  rw [pow_add]
  norm_num
  linarith

theorem separate {n v : ℕ} {p : ℤ[X]} (hn : p.natDegree = n) (hp : p ≠ 0)
    (hv : 1 ≤ v) (hs : small p v) {z w : ℂ} (hz : zeroAt p z) (hw : zeroAt p w)
    (hne : w ≠ z) : 64*(n:ℝ)*(1 / 2^(precision n v)) < dist w z := by
  obtain ⟨_,hl⟩ := (distances n).choose_spec.2 p v hn hp hv hs w z hw hz
  exact radius n _ (gap (dist_pos.mpr hne) hl)

end SU8.SpectrumHeight
