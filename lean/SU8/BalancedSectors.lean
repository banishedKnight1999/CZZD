import SU8.TracePhase

/-! After the determinant and trace phases are fixed, the first
layer leaves two special unitary sectors with the same spectrum. -/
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
structure Factors where
  layer : Layer
  basis : Single
  phase : Circle
  x : Single
  y : Single

def Factors.fields (p : Factors) := (p.layer,p.basis,p.phase,p.x,p.y)

instance coordinatesFactors : Coordinates Factors where
  check F x := Ok F (fun d => (x d).fields)
  substitute t h := h.pull t

structure Balanced (H : Pair) (p : Factors) : Prop where
  special : p.basis ∈ SU B
  x : p.x ∈ SU B
  y : p.y ∈ SU B
  same : trace p.x = trace p.y
  identify : prep p.layer p.basis H =
    RightLayers.sectors (p.phase.val • p.x) (conj p.phase.val • p.y)

def finish (l : Layer) (L : Single) (X Y : Single) : Factors :=
  let w := detPhase X
  let U := remove w X
  let V := remove (flip w) Y
  let z := tracePhase (U-V)
  ⟨{l with x := z},L,w,sandwichZ z U,sandwichZ z V⟩

variable {H : Pair} {L X Y : Single} {l : Layer}

theorem finish_ok (u : H ∈ SU P) (a : l.x = oneC) (b : L ∈ SU B)
    (e : prep l L H = RightLayers.sectors X Y) : Balanced H (finish l L X Y) := by
  have h : RightLayers.sectors X Y ∈ SU P := by
    rw [← e]
    exact (SU P).mul_mem ((SU P).mul_mem (tensor_su (SU B).one_mem (adj b))
      ((SU P).mul_mem ((SU P).mul_mem (lp l) u) (adj (ln l))))
      (tensor_su (SU B).one_mem b)
  obtain ⟨t,v⟩ := split_special h
  refine ⟨b,sandwich_special t _,sandwich_special v _,equal_trace t v,?_⟩
  let w := detPhase X
  have r : prep l L H =
      RightLayers.sectors (w.val • remove w X) (conj w.val • remove (flip w) Y) :=
    e.trans (congrArg₂ RightLayers.sectors (restore w X) (restore (flip w) Y))
  simp only [finish]
  rw [prep_change a,r,← s_same,mult,mult,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]
  rfl

def balance (H : Pair) (A r : Single) (a : A ∈ SU B) :=
  let l := firstLayer H A r a
  let L := directionBasis (common r (gram H A 0) (gram H A 1))
  let Y := prep l L H
  finish l L (slc Y 0) (slc Y 1)

theorem balance_ok (h : H ∈ SU P) {A r : Single} (g : RightAlignment.aligned H A r) :
    Balanced H (balance H A r g.1) := by
  obtain ⟨a,b,c,e⟩ := firstLayer_ok h g
  exact finish_ok h a (direction_special _) (split_sectors b c e)

end SU8.GateRun
