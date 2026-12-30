import SU8.MarkerAxes
import SU8.MarkerChoice

/-! The remaining two coordinate planes complete the finite
support check for the two symmetric-pair factors. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
theorem valid8 (h : accepts r m 8) : Fits r m (trial r 8) := by
  change m 3 = m 1 at h
  change Fits r m (mix (-r 3) (r 1) (fun u v =>
    (quat 0 u 0 v,quat 0 u 0 v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 u 0 v 0 u 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid9 (h : accepts r m 9) : Fits r m (trial r 9) := by
  change m 3 = -m 1 at h
  change Fits r m (mix (r 2) (r 0) (fun u v =>
    (quat u 0 v 0,quat u 0 v 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u 0 v 0 u 0 v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid10 (h : accepts r m 10) : Fits r m (trial r 10) := by
  change m 2 = m 0 at h
  change Fits r m (mix (-r 3) (r 1) (fun u v =>
    (quat 0 u 0 (-v),quat 0 u 0 v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 u 0 (-v) 0 u 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid11 (h : accepts r m 11) : Fits r m (trial r 11) := by
  change m 2 = -m 0 at h
  change Fits r m (mix (r 2) (r 0) (fun u v =>
    (quat u 0 (-v) 0,quat u 0 v 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u 0 (-v) 0 u 0 v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid12 (h : accepts r m 12) : Fits r m (trial r 12) := by
  change m 3 = m 2 at h
  change Fits r m (mix (r 2) (-r 3) (fun u v =>
    (quat u v 0 0,quat u v 0 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u v 0 0 u v 0 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid13 (h : accepts r m 13) : Fits r m (trial r 13) := by
  change m 3 = -m 2 at h
  change Fits r m (mix (r 0) (r 1) (fun u v =>
    (quat 0 0 u v,quat 0 0 u v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 0 u v 0 0 u v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid14 (h : accepts r m 14) : Fits r m (trial r 14) := by
  change m 1 = m 0 at h
  change Fits r m (mix (r 2) (-r 3) (fun u v =>
    (quat u (-v) 0 0,quat u v 0 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u (-v) 0 0 u v 0 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid15 (h : accepts r m 15) : Fits r m (trial r 15) := by
  change m 1 = -m 0 at h
  change Fits r m (mix (r 0) (r 1) (fun u v =>
    (quat 0 0 u (-v),quat 0 0 u v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 0 u (-v) 0 0 u v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem trial_ok {i : Fin 16} (h : accepts r m i) : Fits r m (trial r i) := by
  fin_cases i
  · exact valid0 h
  · exact valid1 h
  · exact valid2 h
  · exact valid3 h
  · exact valid4 h
  · exact valid5 h
  · exact valid6 h
  · exact valid7 h
  · exact valid8 h
  · exact valid9 h
  · exact valid10 h
  · exact valid11 h
  · exact valid12 h
  · exact valid13 h
  · exact valid14 h
  exact valid15 h

def selected (r : Rv) (x y z : Circle) (h : Cases r x y z) :=
  trial r (select r x y z h)

theorem selected_ok (h : Cases r x y z) :
    Fits r (signs x y z) (selected r x y z h) := trial_ok (first h).choose_spec.1

end SU8.SharedGate
