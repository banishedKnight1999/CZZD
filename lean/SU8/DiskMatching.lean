import SU8.ComplexGrid

/-! Integer comparison on two grids. Within the certified sets,
this recognizes equality of the underlying roots. -/
open Polynomial SU8.IsolationDisk SU8.SpectrumHeight
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1000000

def offset (k l : ℕ) (x y : G) := (2:G)^l*x - (2:G)^k*y

def check (m k l : ℕ) (x y : G) : Bool :=
  decide ((offset k l x y).norm * ((2:ℤ)^m)^2 ≤ ((2:ℤ)*2^(k+l))^2)

theorem distance (k l : ℕ) (x y : G) :
    ((offset k l x y).norm:ℝ) = (2^(k+l)*dist (point k x) (point l y))^2 := by
  have h : toC (offset k l x y) = 2^(k+l)*(point k x-point l y) := by
    rw [offset,map_sub,map_mul,map_mul,map_pow,map_pow,map_ofNat,point,point,pow_add]
    have hn : (2:ℂ) ≠ 0 := by norm_num
    field_simp
    ring
  rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
  change ‖toC (offset k l x y)‖^2 = _
  rw [h,norm_mul,norm_pow,Complex.norm_ofNat,dist_eq_norm]

theorem check_spec (m k l : ℕ) (x y : G) :
    check m k l x y = true ↔ dist (point k x) (point l y) ≤ 2*tick m := by
  rw [check,decide_eq_true_eq,← Int.cast_le (R:=ℝ)]
  push_cast
  rw [distance,← mul_pow,sq_le_sq₀ (by positivity) (by positivity),mul_assoc,
    mul_comm 2 (2^(k+l):ℝ),mul_le_mul_iff_of_pos_left (by positivity),tick,
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]

def same (n v m l : ℕ) := check m (bits n v m) (bits n v l)

variable {n v m l : ℕ} {p : ℤ[X]} {x y : G} {z w : ℂ}

theorem tick_le (h : m ≤ l) : tick l ≤ tick m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem same_root (h : m ≤ l) (hx : dist (gridAt n v m x) z < tick m)
    (hy : dist (gridAt n v l y) z < tick l) :
    same n v m l x y = true := by
  rw [same,check_spec]
  apply le_trans (dist_triangle _ z _)
  rw [dist_comm z]
  exact (add_le_add hx.le (hy.le.trans (tick_le h))).trans (by rw [two_mul])

theorem Data.sound (d : Data n v p) (hn : 1 ≤ n) (hm : m = precision n v) (h : m ≤ l)
    (hz : zeroAt p z) (hw : zeroAt p w)
    (hx : dist (gridAt n v m x) z < tick m) (hy : dist (gridAt n v l y) w < tick l)
    (he : same n v m l x y = true) : z = w := by
  by_contra bad
  have e := separate d.degree d.nonzero d.positive d.small hw hz bad
  rw [← hm] at e
  change 64*(n:ℝ)*tick m < dist z w at e
  rw [same,check_spec] at he
  change dist (gridAt n v m x) (gridAt n v l y) ≤ _ at he
  have hg := (dist_triangle z (gridAt n v m x) w).trans
    (add_le_add le_rfl (dist_triangle _ (gridAt n v l y) _))
  rw [dist_comm z (gridAt n v m x)] at hg
  have j : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have r := le_mul_of_one_le_left (tick_pos m).le j
  linarith [tick_le h,tick_pos m]

end SU8.RootIsolation
