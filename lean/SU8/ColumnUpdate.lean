import SU8.UnitColumn

/-! A unitary rank-one update installs the prescribed
column while fixing every coordinate outside its support. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def outer (v : Vec) : M4 := fun i j => v i * conj (v j)
def reflect (k : I4) (v : Vec) : M4 := 1 - (denom k v)⁻¹ • outer (diff k v)

theorem outer_adj (v : Vec) : (outer v)ᴴ = outer v := by
  ext i j
  simp [outer,Complex.star_def,mul_comm]

theorem outer_sq (v : Vec) : outer v * outer v = (mass v:ℂ) • outer v := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,← scalar,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold outer;ring

theorem scalar_identity (z : ℂ) :
    (conj z)⁻¹ * z⁻¹ * (z+conj z) = (conj z)⁻¹ + z⁻¹ := by
  by_cases a : z = 0
  · simp [a]
  have b : conj z ≠ 0 := by simpa using a
  field_simp

theorem reflect_unit {v : Vec} (h : mass v = 1) (k : I4) : Un (reflect k v) := by
  rw [Un,reflect,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
    Complex.star_def,map_inv₀,outer_adj,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,outer_sq,smul_smul,smul_smul,
    diff_mass h,scalar_identity,add_smul]
  abel

theorem reflect_column {v : Vec} (h : mass v = 1) (k i : I4) :
    reflect k v i k = v i := by
  by_cases a : denom k v = 0
  · rw [reflect,a,_root_.inv_zero,zero_smul,sub_zero,denom_zero h a]
    by_cases e : i = k <;> simp [one_apply,axisVec,e,Pi.single_apply]
  rw [reflect,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,outer,
    show conj (diff k v k) = denom k v by simp [diff,axisVec,denom],
    mul_left_comm,inv_mul_cancel₀ a,mul_one]
  have b : (1:M4) i k = axisVec k i := by simp [axisVec,Pi.single_apply,one_apply]
  rw [b,diff,Pi.sub_apply,sub_sub_cancel]

theorem unchanged (v : Vec) {k i : I4} (e : i ≠ k) (h : v i = 0) (j : I4) :
    reflect k v i j = (1:M4) i j ∧ reflect k v j i = (1:M4) j i := by
  simp [reflect,outer,diff,axisVec,h,Pi.single_eq_of_ne e]

end SU8.OrderedBasis
