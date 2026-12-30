import SU8.ThirdGate

/-! Identify the local scalar with the real triple product in
the original coordinates of the paper. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
open SU8.QuaternionLift (cross)

theorem pauli_triple (d n v : V 3) :
    (trace (mat d * mat n * mat v)).im = 2 * (d ⬝ᵥ cross n v) := by
  simp [trace,mat,RightTilt.sigma,dotProduct,Fin.sum_univ_three,cross,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem coefficient (d : Samples) :
    (conj (nEntry d).val * vEntry d).im =
      vec (axisD d) ⬝ᵥ cross (nR d) (vec (vectorV d)) := by
  have t := pauli_triple (vec (axisD d)) (nR d) (vec (vectorV d))
  have h := transport_ok d
  rw [vec_eq h.2.1.1,vec_eq h.1,← cov_trace (localFrame_unit d),cov_mul (localFrame_unit d),
    cov_mul (localFrame_unit d),vEntry_eq,← Hn,nEntry_eq] at t
  have m : cov (localFrame d) (axisD d) = pauliZ := by
    have a := h.2.1
    exact free_diag a.1.1 (axis_un a) a.1.2
  rw [m] at t
  simp [trace,pauliZ,bare,eqAxis,Matrix.mul_apply,Fin.sum_univ_two] at t
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linarith

theorem angle_equation (d : Samples) :
    let z := (zR d).val * (zR d).val
    cR d * z.re + (vec (axisD d) ⬝ᵥ cross (nR d) (vec (vectorV d))) * z.im = 0 := by
  rw [← coefficient]
  exact GateRun.double_zero _ _

end SU8.ThirdLayer
