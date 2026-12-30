import SU8.GaussianResidual
import SU8.CoordinateFormula

/-! Generate a Cartesian product of real grid lists. The two
coordinate eliminants are fixed in advance for each degree. -/
open Polynomial SU8.BitCost SU8.RootFamily SU8.IsolationDisk SU8.SpectrumHeight
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1000000

def formulas (n : ℕ) (s : Bool) := (coordinates n s).choose
def height (n v : ℕ) := (weight (formulas n false) + weight (formulas n true))*v
def column (n : ℕ) (p : ℤ[X]) (s : Bool) := (formulas n s).map (run p.coeff)

def pairs (l r : List ℤ) : List G := l.flatMap fun a => r.map fun b => ⟨a,b⟩

def boxes (n v κ : ℕ) (p : ℤ[X]) :=
  pairs (Newton.grid (height n v) κ (column n p false))
    (Newton.grid (height n v) κ (column n p true))

structure Data (n v : ℕ) (p : ℤ[X]) : Prop where
  degree : p.natDegree = n
  nonzero : p ≠ 0
  positive : 1 ≤ v
  small : RootFamily.small p v

variable {n v : ℕ} {p : ℤ[X]} {z : ℂ}

theorem Data.rep (d : Data n v p) (hz : zeroAt p z) (s : Bool) :
    presents (height n v) (column n p s) (component s z) := by
  apply enlarge ((coordinates n s).choose_spec p v d.degree d.nonzero d.positive d.small z hz)
  apply Nat.mul_le_mul_right v
  change weight (formulas n s) ≤ _
  cases s <;> omega

theorem Data.bound (d : Data n v p) (hz : zeroAt p z) :
    ‖z‖ ≤ 2^(height n v+2) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have a : |z.re| ≤ 2^(height n v)+1 := root_size (d.rep hz false)
  have b : |z.im| ≤ 2^(height n v)+1 := root_size (d.rep hz true)
  have h : 1 ≤ (2:ℝ)^(height n v) := one_le_pow₀ (by norm_num)
  rw [pow_add]
  linarith

theorem Data.approx (d : Data n v p) (hz : zeroAt p z) (κ : ℕ) :
    ∃ x ∈ boxes n v κ p, dist (point κ x) z ≤ 4/2^κ := by
  obtain ⟨a,ha,ea⟩ := Newton.grid_spec (d.rep hz false) κ
  obtain ⟨b,hb,eb⟩ := Newton.grid_spec (d.rep hz true) κ
  refine ⟨⟨a,b⟩,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,re,im]
  apply (add_le_add ea eb).trans
  rw [← add_div]
  exact le_of_eq (by norm_num)

end SU8.RootIsolation
