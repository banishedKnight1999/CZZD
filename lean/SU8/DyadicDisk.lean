import SU8.SeparationBits
import SU8.SortRoots
import SU8.DecisionCost

/-! Dyadic centres and radii. Isolation uses two approximations at
one extra bit. Later tests use only the real coordinate stream. -/
open Polynomial SU8.RootFamily SU8.Refinement SU8.IntegerProbe SU8.SpectrumHeight
noncomputable section
namespace SU8.IsolationDisk
set_option maxHeartbeats 900000

def mesh (x : ℝ) : Digits := fun κ => ⌊x * 2^κ⌋

theorem mesh_accurate (x : ℝ) : Accurate (stream (mesh x)) x := by
  intro κ
  rw [stream,mesh]
  push_cast
  have h := Int.floor_le (x * 2^κ)
  have g := Int.lt_floor_add_one (x * 2^κ)
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^κ)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

def make (k : ℕ) (a b : Digits) : Disk :=
  ⟨stream a (k+1),stream b (k+1),1/2^k,stream a⟩

theorem near {a b : Digits} {z : ℂ} (ha : Accurate (stream a) z.re)
    (hb : Accurate (stream b) z.im) (k : ℕ) :
    dist (base (make k a b)) z ≤ ((make k a b).radius:ℝ) := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have h := add_le_add (ha (k+1)) (hb (k+1))
  change |(stream a (k+1):ℝ)-z.re| + |(stream b (k+1):ℝ)-z.im| ≤ ((1/2^k:ℚ):ℝ)
  push_cast
  apply h.trans
  rw [pow_succ]
  field_simp
  exact le_of_eq (by ring)

variable {n v : ℕ} {p : ℤ[X]}

theorem isolates (hn : p.natDegree = n) (hp : p ≠ 0) (hv : 1 ≤ v) (hs : small p v)
    {a b : Digits} {z : ℂ} (hz : zeroAt p z) (ha : Accurate (stream a) z.re)
    (hb : Accurate (stream b) z.im) :
    Isolates p (make (precision n v) a b) z := by
  refine ⟨hz,near ha hb _,?_,ha⟩
  intro w hw hne
  rw [hn]
  simp only [make,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  exact separate hn hp hv hs hz hw hne

theorem single (h : 0 < p.natDegree) {a : Disk} {z w : ℂ}
    (hz : Isolates p a z) (hw : Isolates p a w) : z = w := by
  by_contra he
  have d := hw.margin h hz.root he
  have e := dist_triangle z (base a) w
  rw [dist_comm z (base a)] at e
  linarith [hz.inside,hw.inside,dist_nonneg (x:=base a) (y:=z)]

end SU8.IsolationDisk
