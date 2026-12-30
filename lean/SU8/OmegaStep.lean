import SU8.OutputPreparation

/-! Construct the two local rotations from a checked support.
The second is symmetric and the resulting matrix is fixed by spin transpose. -/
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
open SU8.LeftBorder

def adjust (L E R : Single) := L * E * (Rᵀ)ᴴ

theorem adjust_unit {L R E : Single} (l : L ∈ SU B) (v : E ∈ SU B) (t : R ∈ SU B) :
    adjust L E R ∈ SU B := Sectors.su_mul (Sectors.su_mul l v) (su_bar t)

theorem adjust_cost {L E R : D₀ → Single} (a : Ok F L) (b : Ok F E) (c : Ok F R) :
    Ok F (fun d => adjust (L d) (E d) (R d)) := (a.mul b).mul c.transpose.adj

theorem fit_symmetry {L M R S : Single} {p : Pairing} {X Y : Pair}
    (a : L ∈ SU B) (b : M ∈ SU B) (f : Fits r (signs x y z) p)
    (e : Y=(L ⊗ₖ M)*central x y z*(R ⊗ₖ S)*X) :
    let K := J * Xᵀ * (adjust L p.1 R ⊗ₖ adjust M p.2 S)ᴴ * Y
    K = RightLayers.dual K := by
  have k := f.2.2.2
  rw [central_exact] at k
  have h : (central x y z)ᴴ * (p.1 ⊗ₖ p.2) * central x y z = (p.1 ⊗ₖ p.2)ᵀ := by
    rw [Matrix.mul_assoc,k,← Matrix.mul_assoc,show (central x y z)ᴴ * central x y z=1
      from central_un x y z,Matrix.one_mul]
  have t := Cartan.symmetric_pair (central_un x y z) (central_sym x y z) (uu (tensor_su a b))
    h e spin_laws.1 spin_laws.2
  dsimp only at t
  rw [tensor_bar,← mul_kronecker_mul,← mul_kronecker_mul] at t
  exact t

end SU8.SharedGate
