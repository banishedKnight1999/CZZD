import SU8.QuaternionMetric

/-! Here δ is the angle grid spacing parameter Δ in the paper.
The coordinate floor before normalization is Δ, with positive sign at zero. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
def clamp (δ x : ℝ) := if |x| < δ then if x < 0 then -δ else δ else x
def raised (δ : ℝ) (v : Col) : Col := fun i => clamp δ (v i)
def adjusted (δ : ℝ) (v : Col) := normalize4 (raised δ v)

theorem clamp_bounds (s : Scale δ) (x : ℝ) :
    δ ≤ |clamp δ x| ∧ |clamp δ x - x| ≤ δ := by
  unfold clamp
  split
  next a =>
    split
    · rw [abs_neg,abs_of_pos s.1]
      exact ⟨le_rfl,abs_le.mpr (by constructor <;> linarith [(abs_lt.mp a).1])⟩
    rw [abs_of_pos s.1]
    exact ⟨le_rfl,abs_le.mpr (by constructor <;> linarith [(abs_lt.mp a).2])⟩
  next a => exact ⟨le_of_not_gt a,by rw [sub_self,abs_zero];exact s.1.le⟩

theorem raised_ne (s : Scale δ) (v : Col) : raised δ v ≠ 0 := by
  intro e
  have t : δ ≤ |raised δ v 0| := (clamp_bounds s _).1
  simp [e] at t
  exact (not_le_of_gt s.1) t

theorem raised_distance (s : Scale δ) (v : Col) : norm4 (raised δ v-v) ≤ 2*δ := by
  rw [norm4,Real.sqrt_le_iff]
  refine ⟨by linarith [s.1],?_⟩
  have k (i : Fin 4) : (raised δ v-v) i * (raised δ v-v) i ≤ δ^2 := by
    rw [← sq]
    exact sq_le_sq.mpr ((clamp_bounds s (v i)).2.trans (le_abs_self _))
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => k i)).trans_eq (by
    simp [Finset.sum_const];ring)

theorem adjusted_unit (s : Scale δ) (v : Col) :
    dot (adjusted δ v) (adjusted δ v) = 1 := (normalize4_spec (raised_ne s v)).2.1

theorem adjusted_distance (s : Scale δ) {v : Col} (a : dot v v = 1) :
    norm4 (adjusted δ v-v) ≤ 4*δ :=
  (normalized_distance (raised_ne s v) a).trans (by linarith [raised_distance s v])

theorem adjusted_floor (s : Scale δ) {v : Col} (a : dot v v = 1) (i : Fin 4) :
    δ/2 < |adjusted δ v i| := by
  have b := (norm4_difference (raised δ v) v).trans (raised_distance s v)
  rw [norm4_unit a] at b
  have c : δ ≤ |raised δ v i| := (clamp_bounds s _).1
  have p : 0 < norm4 (raised δ v) := lt_of_le_of_ne (Real.sqrt_nonneg _)
    (normalize4_spec (raised_ne s v)).1.symm
  rw [adjusted,normalize4,abs_div,abs_of_pos p,lt_div_iff₀ p]
  exact lt_of_lt_of_le (by nlinarith [s.1,s.2,(abs_le.mp b).2]) c

end SU8.RegularShift
