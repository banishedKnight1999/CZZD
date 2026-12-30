import SU8.CommonSectors
import SU8.FirstGateCosts

/-! Remove reciprocal phases by taking one square root of the
first determinant and conjugating it for the other sector. -/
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
def detPhase (X : Single) := sqrtPhase (argument X.det)
def remove (z : Circle) (X : Single) := conj z.val • X

theorem detPhase_eq {X : Single} (a : Un X) :
    (detPhase X).val * (detPhase X).val = X.det := by
  rw [detPhase,sqrtPhase_square]
  simpa only [det_circle a,Complex.ofReal_one,mul_one] using recover_argument X.det

theorem restore (z : Circle) (X : Single) : X = z.val • remove z X := by
  rw [remove,smul_smul,mul_comm,conj_unit,one_smul]

theorem remove_special {X : Single} {z : Circle} (a : Un X)
    (b : z.val * z.val = X.det) : remove z X ∈ SU B := by
  obtain ⟨V,h,rfl⟩ := extract a b
  rw [remove,smul_smul,conj_unit,one_smul]
  exact h

theorem split_special {U V : Single} (h : RightLayers.sectors U V ∈ SU P) :
    remove (detPhase U) U ∈ SU B ∧ remove (flip (detPhase U)) V ∈ SU B := by
  have ht : (RightLayers.sectors U V)ᴴ * RightLayers.sectors U V = 1 := uu h
  rw [sector_adj,mult,← one_kronecker_one (m:=B) (n:=B),← s_same] at ht
  have hu : Un U := by simpa only [slc_zero] using congrArg (slc · 0) ht
  have hv : Un V := by simpa only [slc_one] using congrArg (slc · 1) ht
  have g := detPhase_eq hu
  have p := (mem_specialUnitaryGroup_iff.mp h).2
  rw [s_det,← g] at p
  refine ⟨remove_special hu g,remove_special hv ?_⟩
  let z := detPhase U
  change conj z.val * conj z.val = V.det
  calc
    _ = conj z.val * conj z.val * (z.val*z.val*V.det) := by rw [show z.val*z.val*V.det=1 from p,mul_one]
    _ = conj z.val * z.val * (conj z.val * z.val) * V.det := by ring
    _ = _ := by rw [conj_unit,one_mul,one_mul]

theorem detPhase_cost {T : Samples → Single} (u : Ok live T) :
    Ok live (fun d => detPhase (T d)) :=
  Ok.sqrtPhase (selectable problem8) u.det.argument

theorem remove_cost {u : D₀ → Circle} {v : D₀ → Single} (a : Ok F u) (b : Ok F v) :
    Ok F (fun d => remove (u d) (v d)) := b.scale a.val.conj

end SU8.GateRun
