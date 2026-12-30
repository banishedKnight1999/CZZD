import SU8.EighthLayer

/-! Track the absolute third-wire frame. The scalar fallback
cancels the accumulated real rotations and returns precisely to Z. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalSectors
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U V W X Y F₀ F₁ : Single} {p q t r k u v : Circle}
open SU8.ControlledBasis
def absolute (A : Pair) := times (m6Angle A) (n7 A)

theorem y_times (s t : Circle) : y s * y t = y (times s t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [y,frame,rotY,spin,Reconstruct.times,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def] <;> ring

theorem absolute_fallback (A : Pair) (b : spinVec U = 0) (c : spinVec V = 0) :
    y (m6Angle A) * y (n7 A) * y (eighth (absolute A) U V) = 1 := by
  rw [eighth,if_pos b,if_pos c,y_times,absolute,← y_adj_finish,(un_of_su (y_su _)).right]

variable {D : Samples → Pair}
theorem m6Angle_cost (h : Ok live D) : Ok live (fun d => m6Angle (D d)) :=
  sixth_cost (initial_cost h)
theorem n7_cost (h : Ok live D) : Ok live (fun d => n7 (D d)) :=
  seventh_cost (m6Angle_cost h) (dVec_cost (recovered_cost h))
theorem r6_cost (h : Ok live D) : Ok live (fun d => r6 (D d)) :=
  rho_cost (m6Angle_cost h) (dVec_cost (recovered_cost h))
theorem k7_cost (h : Ok live D) : Ok live (fun d => k7 (D d)) :=
  angleK_cost (aVec_cost (recovered_cost h)) (cVec_cost (recovered_cost h))
theorem absolute_cost (h : Ok live D) : Ok live (fun d => absolute (D d)) :=
  (m6Angle_cost h).timesC (n7_cost h)

end SU8.FinalSectors
