import SU8.TiltCosts

/-! Normalize the second vector to select the common meridian.
If it vanishes, use the north pole and the trivial longitude. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.AdjustInput
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.RightPlane
variable {Q r : Single}
def unitOrZ (H : Single) :=
  if vec H = 0 then pauliZ else mat (normalized (vec H))

theorem unitOrZ_axis (H : Single) : Axis (unitOrZ H) := by
  unfold unitOrZ
  split
  · exact axis_z
  next h => exact unit_mat (normalized_unit h)

theorem unitOrZ_eq {H : Single} (h : Vec H) :
    H = (len (vec H):ℂ) • unitOrZ H := by
  have eq := (vec_eq h).symm.trans (PauliVector.factor (vec H))
  unfold unitOrZ
  split
  next a => rw [a] at eq ⊢;simpa [len] using eq
  exact eq

theorem unitOrZ_cost {x : Samples → Single} (h : Ok live x) :
    Ok live (fun d => unitOrZ (x d)) :=
  Ok.branch ((vec_cost h).eq (zero_cost live)) (Ok.pauliZ live)
    (mat_cost (normalized_cost (vec_cost h)))

def mR (j : Samples) := unitOrZ (vectorW j)
def etaR (j : Samples) := longitude (mR j 0 1)
def tR (j : Samples) := pitch (etaR j) (mR j)
def cR (j : Samples) := len (vec (vectorW j))

theorem mR_ok (j : Samples) :
    mR j = basis (etaR j) (tR j) * pauliZ * (basis (etaR j) (tR j))ᴴ := by
  have h : Axis (mR j) := unitOrZ_axis _
  exact free_eq h.1.1 (axis_un h) h.1.2

theorem w_ok (j : Samples) :
    vectorW j = basis (etaR j) (tR j) * ((cR j:ℂ) • pauliZ) *
      (basis (etaR j) (tR j))ᴴ := by
  rw [Matrix.mul_smul,Matrix.smul_mul,← mR_ok]
  exact unitOrZ_eq (transport_ok j).2.2.1

theorem mR_cost : Ok live mR := unitOrZ_cost vectorW_cost
theorem etaR_cost : Ok live etaR := longitude_cost (mR_cost.cell 0 1)
theorem tR_cost : Ok live tR := pitch_cost etaR_cost mR_cost
theorem cR_cost : Reg live cR := len_cost (vec_cost vectorW_cost)

end SU8.AdjustInput
