import SU8.SeventhEdge
import SU8.JointSectorProduct
import SU8.JointSectorCosts

/-! Assemble the two last steps. The only change of basis on
the third wire between these steps is the inverse real rotation. -/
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
structure LastTwo where
  F : Single
  U : Single
  V : Single
  W : Single
  u : Circle
  v : Circle
  w : Circle
  a : Circle
  b : Circle
  c : Circle
  h : Circle

def LastTwo.eval (g : LastTwo) :=
  tensor (rotZ g.u) g.F g.U * slab g.w g.v g.a * tensor 1 g.V (y g.h) *
    slab oneC g.b g.c * tensor 1 g.W 1

structure LastTwo.Valid (g : LastTwo) : Prop where
  f : g.F ∈ SU B
  u : g.U ∈ SU B
  v : g.V ∈ SU B
  w : g.W ∈ SU B

def lastTwo (s e k : Circle) (T U : Single) : LastTwo :=
  let A := special T
  let B' := special U
  let p := detPhase T
  let q := detPhase U
  let t := correction A B'
  ⟨fx * rotZ (sigma8 p q e),output3 s A B',edgeBasis t k,edgeRight t k,
    alpha p q,Reconstruct.flip (halfC s A B'),gamma p q e,Reconstruct.flip (halfB s A B'),
    Reconstruct.flip (beta A B'),edgeAngle t k,Reconstruct.flip (jointAngle s A B')⟩

theorem lastTwo_exact (s e k : Circle) (a : Un U) (b : Un V) :
    let g := lastTwo s e k U V
    g.Valid ∧ tensor 1 fx 1 * quad U V e * back (sy k)ᴴ = g.eval := by
  have he := outer_exact s e a b
  let t := correction (special U) (special V)
  obtain ⟨hA,hC,hh⟩ := edge_exact (beta (special U) (special V)) t k
  have hF := (four_parts s (special_unit a) (special_unit b)).1
  refine ⟨⟨su_mul su_fx (su_z _),hF,hA,hC⟩,?_⟩
  dsimp only at he
  rw [retract he,← Matrix.mul_assoc (tensor 1 fx 1),Matrix.mul_assoc _ (back (zz2 _)),back_mul,
    ← Matrix.mul_assoc (tensor 1 fx 1),Matrix.mul_assoc _ (dual oneC _),hh]
  simp only [← Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_assoc _ (tensor 1 1 (y _)) (tensor 1 (edgeBasis t k) 1),tensor_mul,Matrix.one_mul,
    Matrix.one_mul,Matrix.mul_one]
  rfl

end SU8.FinalSectors
