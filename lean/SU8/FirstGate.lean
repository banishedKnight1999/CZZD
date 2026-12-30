import SU8.ComputedGram
import SU8.LayerCosts

/-! The explicitly computed first layer makes all four blocks
commute with the same nonscalar Hermitian matrix. -/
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
open SU8.InputCubic
variable {H : Pair} {A r : Single}

def localize (H : Pair) (A : Single) :=
  (Aᴴ ⊗ₖ (1:Single))*H*(A ⊗ₖ (1:Single))

def gram (H : Pair) (A : Single) (j : B) :=
  let C := RightLayers.blk (localize H A) j j
  Cᴴ * C

def firstLayer (H : Pair) (A r : Single) (a : A ∈ SU B) : Layer :=
  let X := gram H A 0
  let Y := gram H A 1
  first A (axes r (X-Y)) a (axes_special _ _) (halfTurn r) (coupling r X Y)

theorem firstLayer_ok (hu : H ∈ SU P) (hg : RightAlignment.aligned H A r) :
    let l := firstLayer H A r hg.1
    let G := common r (gram H A 0) (gram H A 1)
    l.x = oneC ∧ Gᴴ = G ∧ ¬ Sc G ∧
      ∀ i j : B, RightLayers.blk (l.pos*H*l.negᴴ) i j * G =
        G * RightLayers.blk (l.pos*H*l.negᴴ) i j := by
  have a := hg.1
  obtain ⟨_,hr,hc,hb,hm,hne⟩ := hg
  let X := gram H A 0
  let Y := gram H A 1
  let V := axes r (X-Y)
  let j := halfTurn r
  let d := coupling r X Y
  let l := firstLayer H A r a
  have hk : Un (localize H A) := uu ((SU P).mul_mem ((SU P).mul_mem
      (tensor_su (adj a) (SU B).one_mem) hu) (tensor_su a (SU B).one_mem))
  obtain ⟨ht,hd⟩ := spec hk
  have hx : Xᴴ=X := by simp [X,gram]
  have hy : Yᴴ=Y := by simp [Y,gram]
  have he := equal_gram hr hx hy ht hd hm
  have hn := different hne he
  have hj := signed_half hr (X-Y)
  have hV : Un V := uu (axes_special _ _)
  have p := aligned hV (z_unit j) (z_unit d).adj hj (C:=RightLayers.blk (localize H A) 0 0)
    (signed_motion hr hc)
  have q := aligned hV (z_unit j) (z_unit d) hj (C:=RightLayers.blk (localize H A) 1 1)
    (signed_motion hr hb)
  refine ⟨rfl,cov_h (cov_h (cov_h hx)),hn,?_⟩
  apply centralizer (((uu (lp l)).mul (uu hu)).mul (uu (ln l)).adj)
  · unfold l firstLayer;rw [form_first];exact p.1
  · unfold l firstLayer;rw [form_first];exact p.2
  · unfold l firstLayer;rw [form_first,he];exact q.1
  · unfold l firstLayer;rw [form_first,he];exact q.2

end SU8.GateRun
