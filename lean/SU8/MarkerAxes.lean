import SU8.MarkerSupports

/-! The four original axes and the four choices in the first
Cartan coordinate plane preserve the required symmetry. -/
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
theorem valid0 (h : accepts r m 0) : Fits r m (trial r 0) := by
  change r 2 = 0 at h
  apply prepare_values 1 0 0 0 1 0 0 0 <;> try simp [h]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table]

theorem valid1 (h : accepts r m 1) : Fits r m (trial r 1) := by
  change r 3 = 0 at h
  apply prepare_values 0 1 0 0 0 1 0 0 <;> try simp [h]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table]

theorem valid2 (h : accepts r m 2) : Fits r m (trial r 2) := by
  change r 0 = 0 at h
  apply prepare_values 0 0 1 0 0 0 1 0 <;> try simp [h]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table]

theorem valid3 (h : accepts r m 3) : Fits r m (trial r 3) := by
  change r 1 = 0 at h
  apply prepare_values 0 0 0 1 0 0 0 1 <;> try simp [h]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table]

theorem valid4 (h : accepts r m 4) : Fits r m (trial r 4) := by
  change m 2 = m 1 at h
  change Fits r m (mix (r 2) (r 1) (fun u v =>
    (quat u 0 0 v,quat u 0 0 v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u 0 0 v u 0 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid5 (h : accepts r m 5) : Fits r m (trial r 5) := by
  change m 2 = -m 1 at h
  change Fits r m (mix (-r 3) (r 0) (fun u v =>
    (quat 0 u v 0,quat 0 u v 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 u v 0 0 u v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid6 (h : accepts r m 6) : Fits r m (trial r 6) := by
  change m 3 = m 0 at h
  change Fits r m (mix (r 2) (r 1) (fun u v =>
    (quat u 0 0 (-v),quat u 0 0 v)))
  apply checked_mix;intro u v hn hy
  refine prepare_values u 0 0 (-v) u 0 0 v (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

theorem valid7 (h : accepts r m 7) : Fits r m (trial r 7) := by
  change m 3 = -m 0 at h
  change Fits r m (mix (-r 3) (r 0) (fun u v =>
    (quat 0 u (-v) 0,quat 0 u v 0)))
  apply checked_mix;intro u v hn hy
  refine prepare_values 0 u (-v) 0 0 u v 0 (by simpa using hn) (by simpa using hn)
    (by simpa using hy) ?_
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [table,h] <;> ring

end SU8.SharedGate
