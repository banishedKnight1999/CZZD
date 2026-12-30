import SU8.CorrelationNorm

/-! Complete a vanishing direction by projecting the first
available standard vector onto the perpendicular plane. The condition
on both lengths rules out a simultaneous zero. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
def unitDir (x u : V 3) :=
  if x=0 then QuaternionLift.tangent u else normalized x

theorem dir_unit (x u : V 3) : unitDir x u ⬝ᵥ unitDir x u = 1 := by
  unfold unitDir
  split
  · exact (QuaternionLift.tangent_properties u).2
  exact normalized_unit (by assumption)

theorem decompose_dir (x u : V 3) : mat x = (len x:ℂ) • mat (unitDir x u) := by
  unfold unitDir
  split
  next a => simp [a,len,mat_zero]
  exact PauliVector.factor _

theorem orth_directions (t : x ⬝ᵥ u=0) (r : x ⬝ᵥ x + u ⬝ᵥ u = 1) :
    unitDir x u ⬝ᵥ unitDir u x = 0 := by
  unfold unitDir
  split_ifs with a b
  · simp [a,b] at r
  · rw [normalized,dotProduct_smul,dotProduct_comm,(QuaternionLift.tangent_properties u).1,
      smul_zero]
  · rw [normalized,smul_dotProduct,(QuaternionLift.tangent_properties x).1,smul_zero]
  rw [normalized,normalized,smul_dotProduct,dotProduct_smul,t,smul_zero,smul_zero]

def kPhase (x u : V 3) := argument ((len x:ℂ)-(len u:ℂ)*Complex.I)
def angleK (x u : V 3) := sqrtPhase (kPhase x u)

theorem angleK_ok (h : x ⬝ᵥ x + u ⬝ᵥ u=1) :
    re2 (angleK x u)=len x ∧ -im2 (angleK x u)=len u := by
  have e := recover_argument ((len x:ℂ)-(len u:ℂ)*Complex.I)
  have b : ‖(len x:ℂ)-(len u:ℂ)*Complex.I‖=1 := by
    rw [sub_eq_add_neg,← neg_mul,← Complex.ofReal_neg]
    exact realCircle _ _ (by rw [neg_sq,len_sq,len_sq,h])
  rw [b,Complex.ofReal_one,mul_one] at e
  simp only [re2,im2,angleK,sqrtPhase_square,kPhase,e]
  simp

variable {g j : Samples → V 3}
theorem unitDir_cost (a : Ok live g) (b : Ok live j) :
    Ok live (fun d => unitDir (g d) (j d)) :=
  Ok.branch (a.eq (zero_cost live)) (QuaternionLift.tangent_cost b) (normalized_cost a)

theorem angleK_cost (a : Ok live g) (b : Ok live j) :
    Ok live (fun d => angleK (g d) (j d)) :=
  Ok.sqrtPhase (selectable problem8) ((len_cost a).cx.sub
     ((len_cost b).cx.mul (Ok.I live))).argument

end SU8.ControlledBasis
