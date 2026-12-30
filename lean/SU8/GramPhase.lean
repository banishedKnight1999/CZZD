import SU8.PauliCosts
import SU8.PauliHalf

/-! Rotate opposite branches by equal and opposite angles.
Use the first fourth root of the off-diagonal phase ratio. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
def alignPhase (x y : ℂ) := if x = 0 then oneC else
  fourthPhase (times (argument y) (flip (argument x)))

theorem align_value {x y : ℂ} (e : ‖x‖ = ‖y‖) : (alignPhase x y).val^4 * x = y := by
  by_cases t : x = 0
  · have a := norm_eq_zero.mp (e.symm.trans (by rw [t,norm_zero]))
    rw [t,mul_zero,a]
  rw [alignPhase,if_neg t,fourthPhase_power]
  change (argument y).val * conj (argument x).val * x = y
  have z : conj (argument x).val * x = ↑‖x‖ := by
    conv_lhs => rhs; rw [← recover_argument x]
    rw [← mul_assoc,conj_unit,one_mul]
  rw [mul_assoc,z,e,recover_argument]

theorem align_eq {X Y : Single} (hx : Xᴴ=X) (hy : Yᴴ=Y)
    (ht : X.trace=Y.trace) (hd : X.det=Y.det) (hz : X 0 0=Y 0 0) :
    let d := alignPhase (X 0 1) (Y 0 1)
    cov (rotZ d)ᴴ X = cov (rotZ d) Y := by
  let d := alignPhase (X 0 1) (Y 0 1)
  rw [tr2,tr2,hz] at ht
  have h1 := add_left_cancel ht
  rw [det_fin_two,det_fin_two,hz,h1,herm10 hx,herm10 hy] at hd
  have he := sub_right_inj.mp hd
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.sq_norm,← Complex.sq_norm] at he
  have g : d.val ^ 4 * X 0 1 = Y 0 1 :=
    align_value ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective he))
  have h2 : cov (rotZ d)ᴴ X 0 1 = cov (rotZ d) Y 0 1 := by
    simp [cov,rotZ,pick,Complex.star_def,diagonal_mul,mul_diagonal]
    rw [← g]
    linear_combination -(d.val^2 * X 0 1) * (congrArg (fun x : ℂ => x^2) (conj_unit d))
  have h0 (i : B) (h : X i i=Y i i) : cov (rotZ d)ᴴ X i i=cov (rotZ d) Y i i := by
    simp [cov,rotZ,diagonal_mul,mul_diagonal,h];ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0 0 hz
  · exact h2
  · exact (herm10 (cov_h hx)).trans (by rw [h2,← herm10 (cov_h hy)];rfl)
  exact h0 1 h1

theorem alignPhase_cost {x y : Samples → ℂ} (a : Ok live x) (b : Ok live y) :
    Ok live (fun d => alignPhase (x d) (y d)) :=
  Ok.branch (a.eq (Ok.zero live ℂ)) (Ok.oneC live)
    (Ok.fourthPhase (selectable problem8) (b.argument.timesC a.argument.flipC))

theorem halfTurn_cost {r : Samples → Single} (a : Ok live r) :
    Ok live (fun d => halfTurn (r d)) :=
  Ok.branch ((spinVec_cost a).eq (zero_cost live)) (Ok.oneC live)
    (Ok.sqrtPhase (selectable problem8) (phase_cost a).flipC)

end SU8.GateRun
