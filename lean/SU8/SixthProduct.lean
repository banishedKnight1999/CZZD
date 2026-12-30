import SU8.SeventhCosts
import SU8.AbsoluteAxis

/-! Prepend step six. The seventh edge 12 is absent and the
sixth edge 12 has angle π/4 for every input. -/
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
structure Tail where
  F : Single
  U : Single
  V : Single
  W : Single
  X₀ : Single
  X₁ : Single
  u : Circle
  v : Circle
  w : Circle
  a : Circle
  b : Circle
  c : Circle
  d : Circle
  h : Circle
  k : Circle
  f : Circle

def Tail.eval (g : Tail) :=
  tensor (rotZ g.u) g.F g.U * slab g.w g.v g.a * tensor 1 g.V (y g.h) *
    slab oneC g.b g.c * tensor 1 g.W (y g.k) * slab quarter g.d g.f * tensor 1 g.X₀ g.X₁

structure Tail.Valid (g : Tail) : Prop where
  F : g.F ∈ SU B
  U : g.U ∈ SU B
  V : g.V ∈ SU B
  W : g.W ∈ SU B
  X₀ : g.X₀ ∈ SU B
  X₁ : g.X₁ ∈ SU B

def splice (g : LastTwo) (H : Single) (m o r n : Circle) : Tail :=
  ⟨g.F,g.U,g.V,g.W * (Hᴴ * (rotZ quarter)ᴴ),fxᴴ,(y m)ᴴ,
    g.u,g.v,g.w,g.a,g.b,g.c,Reconstruct.flip r,g.h,Reconstruct.flip n,Reconstruct.flip o⟩

theorem splice_valid {g : LastTwo} (h : g.Valid) (x : U ∈ SU B) (m o r n : Circle) :
    (splice g U m o r n).Valid :=
  ⟨h.f,h.u,h.v,su_mul h.w (su_mul (su_adj x) (su_adj (su_z quarter))),su_adj su_fx,
    su_adj (y_su m)⟩

theorem splice_eq (g : LastTwo) (H : Single) (m o r n : Circle) :
    g.eval * tensor 1 (Hᴴ * (rotZ quarter)ᴴ) (y n)ᴴ *
      slab quarter (Reconstruct.flip r) (Reconstruct.flip o) * tensor 1 fxᴴ (y m)ᴴ =
      (splice g H m o r n).eval := by
  rw [LastTwo.eval,Matrix.mul_assoc _ (tensor 1 g.W 1) (tensor 1 _ (y n)ᴴ),tensor_mul,
    Matrix.one_mul,Matrix.one_mul,y_adj_finish n]
  rfl

open SU8.ControlledBasis
def tailOf (A : Pair) (e : Circle) :=
  splice (lastTwo (absolute A) e (k7 A) (branch0 A) (branch1 A)) (adjust A)
    (m6Angle A) (o6 A) (r6 A) (n7 A)

theorem tail_exact {A : Pair} (h : A ∈ SU P) (e : Circle) :
    (tailOf A e).Valid ∧ ctrl A ((y e ⊗ₖ (1:Single)) * (Aᵀ)ᴴ) = (tailOf A e).eval := by
  obtain ⟨hu,hv,ht⟩ := realize_transform h (adjust_special _) e (extracted h)
  obtain ⟨l,p⟩ := lastTwo_exact (absolute A) e (k7 A) hu hv
  refine ⟨splice_valid l (adjust_special _) _ _ _ _,?_⟩
  rw [← show bar A = (Aᵀ)ᴴ from rfl,ht,p,splice_eq]
  rfl

end SU8.FinalSectors
