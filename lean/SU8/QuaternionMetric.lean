import SU8.ShiftCosts

/-! Euclidean distance for quaternion coordinates. Renormalizing
a nonzero vector at most doubles its distance from a unit vector. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
variable {v w : Col}

def euclidean (v : Col) : V4 := (WithLp.equiv 2 Col).symm v

theorem norm4_eq (v : Col) : norm4 v = ‖euclidean v‖ := by
  have a : inner (euclidean v) (euclidean v) = dot v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial];rfl
  rw [norm4,← a,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem norm4_unit (u : dot v v = 1) : norm4 v = 1 := by rw [norm4,u,Real.sqrt_one]

theorem norm4_sub (v w : Col) : norm4 (v-w) = ‖euclidean v-euclidean w‖ := norm4_eq _

theorem norm4_triangle (v w z : Col) :
    norm4 (v-z) ≤ norm4 (v-w) + norm4 (w-z) := by
  simp only [norm4_sub]
  simpa only [dist_eq_norm] using dist_triangle (euclidean v) (euclidean w) (euclidean z)

theorem norm4_difference (v w : Col) :
    |norm4 v-norm4 w| ≤ norm4 (v-w) := by
  rw [norm4_sub,norm4_eq,norm4_eq]
  exact abs_norm_sub_norm_le _ _

theorem normalized_distance (a : w ≠ 0) (u : dot v v = 1) :
    norm4 (normalize4 w-v) ≤ 2*norm4 (w-v) := by
  obtain ⟨_,b,e⟩ := normalize4_spec a
  have t : normalize4 w-w = (1-norm4 w) • normalize4 w := by
    funext j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,one_mul,← e]
  have f : norm4 (normalize4 w-w) = |norm4 w - norm4 v| := by
    rw [t,norm4_eq,show euclidean ((1-norm4 w) • normalize4 w) =
      (1-norm4 w) • euclidean (normalize4 w) from rfl,norm_smul,
      ← norm4_eq,norm4_unit b,mul_one,Real.norm_eq_abs,norm4_unit u,abs_sub_comm]
  apply (norm4_triangle _ w _).trans
  rw [f,two_mul]
  exact add_le_add (norm4_difference _ _) le_rfl

end SU8.RegularShift
