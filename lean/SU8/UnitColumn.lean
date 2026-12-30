import SU8.ExplicitRotation

/-! Normalize a complex column. The difference from a
coordinate vector has a useful scalar norm identity. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

abbrev I4 := Fin 4
abbrev Vec := I4 → ℂ

def mass (v : Vec) : ℝ := ∑ j, Complex.normSq (v j)
def normed (v : Vec) : Vec := fun i => v i / (Real.sqrt (mass v):ℂ)
def axisVec (k : I4) : Vec := Pi.single k 1
def diff (k : I4) (v : Vec) := axisVec k-v
def denom (k : I4) (v : Vec) := 1-conj (v k)

theorem mass_zero (v : Vec) : mass v = 0 ↔ v = 0 := by
  rw [mass,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)]
  simp [funext_iff]

theorem mass_pos {v : Vec} (h : v ≠ 0) : 0 < mass v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm (mt (mass_zero v).mp h))

theorem normed_mass {v : Vec} (h : v ≠ 0) : mass (normed v) = 1 := by
  have a := mass_pos h
  simp only [mass,normed,map_div₀,Complex.normSq_ofReal,← sq,← Finset.sum_div]
  change mass v / Real.sqrt (mass v)^2 = 1
  rw [Real.sq_sqrt a.le,div_self a.ne']

theorem scalar (v : Vec) : ∑ i, conj (v i)*v i = (mass v:ℂ) := by
  simp only [mass,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem coord (v : Vec) (k : I4) : ∑ i, conj (axisVec k i) * v i = v k := by
  rw [Finset.sum_eq_single k]
  · simp [axisVec]
  · intro j _ b; simp [axisVec,Pi.single_eq_of_ne b]
  · simp

theorem coord' (v : Vec) (k : I4) : ∑ i, conj (v i) * axisVec k i = conj (v k) := by
  rw [Finset.sum_eq_single k]
  · simp [axisVec]
  · intro j _ b; simp [axisVec,Pi.single_eq_of_ne b]
  · simp

theorem diff_mass {v : Vec} (h : mass v = 1) (k : I4) :
    (mass (diff k v):ℂ) = denom k v + conj (denom k v) := by
  rw [← scalar]
  simp only [diff,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [coord,coord,coord',scalar,h,Complex.ofReal_one,denom,map_sub,map_one,starRingEnd_self_apply]
  simp only [axisVec,Pi.single_eq_same]
  ring

theorem denom_zero {v : Vec} (h : mass v = 1) {k : I4} (a : denom k v = 0) :
    v = axisVec k := by
  have b := diff_mass h k
  rw [a,map_zero,zero_add,Complex.ofReal_eq_zero,mass_zero,diff,sub_eq_zero] at b
  exact b.symm

end SU8.OrderedBasis
