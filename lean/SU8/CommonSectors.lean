import SU8.PauliSpectrum
import SU8.RightSpectator

/-! The eigenspaces are ordered along the normalized Pauli
vector. Slice out the two unitary sectors for phase removal. -/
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
variable {K : Pair} {G : Single}

theorem split_sectors (hh : Gᴴ=G) (hn : ¬ Sc G)
    (hc : ∀ i j, RightLayers.blk K i j * G = G * RightLayers.blk K i j) :
    let L := directionBasis G
    let Y := ((1:Single) ⊗ₖ Lᴴ) * K * ((1:Single) ⊗ₖ L)
    Y = RightLayers.sectors (slc Y 0) (slc Y 1) := by
  let L := directionBasis G
  let e := spectrum G
  have he : cov L G = diagonal e := spectrum_diag hh hn
  have hl := direction_special G
  have hd : e 0 ≠ e 1 := distinct_spectrum hh hn
  let Y := ((1:Single) ⊗ₖ Lᴴ) * K * ((1:Single) ⊗ₖ L)
  have hy (i j : B) : RightLayers.blk Y i j * diagonal e = diagonal e * RightLayers.blk Y i j := by
    dsimp [Y];rw [blk_right,blk_left,← he]
    change cov L (RightLayers.blk K i j) * cov L G = cov L G * cov L (RightLayers.blk K i j)
    rw [← cov_mul (uu hl),← cov_mul (uu hl),hc]
  have h01 (i j : B) : Y (i,0) (j,1) = 0 :=
    diag_central hd (hy i j) (show (0:B)≠1 by decide)
  have h10 (i j : B) : Y (i,1) (j,0) = 0 :=
    diag_central hd (hy i j) (show (1:B)≠0 by decide)
  change Y = RightLayers.sectors (slc Y 0) (slc Y 1)
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases b <;> fin_cases d <;> simp [slc,RightLayers.sectors,pzero,pone,h01,h10]

variable {T : Samples → Single}
theorem mean_cost (a : Ok live T) : Ok live (fun d => mean (T d)) := by
  apply (a.trace.mul (((Ok.one live ℂ).add (Ok.one live ℂ)).cinv)).congr
  intro i
  simp [mean,div_eq_mul_inv,one_add_one_eq_two]

theorem direction_cost (a : Ok live T) : Ok live (fun d => directionBasis (T d)) :=
  free_cost (mat_cost (normalized_cost
    (vec_cost (a.sub ((Ok.one live Single).scale (mean_cost a))))))

end SU8.GateRun
