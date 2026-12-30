import SU8.RemoveCorrelation
import SU8.SeventhEdgeSplit

/-! The determinant of the first branch fixes the phase of the
second. Split the relative gate about the computed axis. -/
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
open SU8.FinalSectors (forkBasis common psi fork_exact)
variable {W : Pair}

def zeta (W : Pair) := GateRun.detPhase (part W 0 0)
def plusL (W : Pair) := GateRun.remove (zeta W) (part W 0 0)
def minusL (W : Pair) := GateRun.remove (Reconstruct.flip (zeta W)) (part W 1 1)
def basisB (W : Pair) := forkBasis (plusL W) (minusL W)
def angleB (W : Pair) := psi (plusL W) (minusL W)
def rightB (W : Pair) := common (plusL W) (minusL W)

theorem fixed_det {X Y : Single} (h : Sectors.blk X Y ∈ SU P) :
    let u := GateRun.detPhase X
    GateRun.remove u X ∈ SU B ∧ GateRun.remove (Reconstruct.flip u) Y ∈ SU B := by
  obtain ⟨hx,hy⟩ := blk_unit (un_of_su h)
  have hd := (mem_specialUnitaryGroup_iff.mp h).2
  rw [LastBlock.blk_det] at hd
  have hu := GateRun.detPhase_eq hx
  refine ⟨GateRun.remove_special hx hu,GateRun.remove_special hy ?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hd)
  rw [hd,← hu,mul_mul_mul_comm]
  let u := GateRun.detPhase X
  change u.val * conj u.val * (u.val * conj u.val) = 1
  rw [mul_comm u.val,conj_unit,one_mul]

theorem block_identity {X Y : Single} {p z : Circle} {a b : Single}
    (hp : GateRun.remove p X = a * rotZ z * b)
    (hm : GateRun.remove (Reconstruct.flip p) Y = a * rotZ (Reconstruct.flip z) * b) :
    Sectors.blk X Y = (rotZ p ⊗ₖ a) * zz2 z * ((1:Single) ⊗ₖ b) := by
  rw [GateRun.restore p X,GateRun.restore (Reconstruct.flip p) Y,hp,hm,
    Sectors.blk_z,Sectors.blk_zz,blk_back,Sectors.blk_mul,Sectors.blk_mul,z_adjoint]
  simp only [Matrix.smul_mul]
  rfl

theorem fixed_block (h : W ∈ SU P) (c : W * LastBlock.Z = LastBlock.Z * W) :
    basisB W ∈ SU B ∧ rightB W ∈ SU B ∧
    W = (rotZ (zeta W) ⊗ₖ basisB W) * zz2 (angleB W) * ((1:Single) ⊗ₖ rightB W) := by
  have e : W = Sectors.blk (part W 0 0) (part W 1 1) := by
    obtain ⟨X,Y,rfl⟩ := LastBlock.intertwiner c
    simp [part_blk]
  have k := fixed_det (e ▸ h : Sectors.blk (part W 0 0) (part W 1 1) ∈ SU P)
  obtain ⟨a,b,r,s⟩ := fork_exact k.1 k.2
  exact ⟨a,b,e.trans (block_identity r s)⟩

end SU8.ThirdLayer
