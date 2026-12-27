import SU8.ExteriorPhase
import SU8.SectorLayer

/-! Emission of the three left layers in temporal order.
The circle on edge 12 at time 6 is fixed. At time 7 there is no such edge. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge SU8.Sectors
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.ExteriorPhase

theorem slab_without_12 (b c : Circle) :
    word [edge e13 b,edge e23 c] = slab oneC b c := by
  rw [← slab_eval]
  simp only [word,one_edge,Matrix.mul_one]

/-- The output triple has spectator Y turns at times 6 and 7, and full frames at 8. -/
theorem left_expansion (g : Native) :
    leftChunk g =
      tensor (frame (rotY g.outY) * rotZ g.outZ) (frame g.out2) (frame g.out3) *
      slab (g.p12 5) (g.p13 6) (g.p23 7) *
      tensor 1 (frame (g.v2 7)) (y g.y7) *
      slab oneC (g.p13 5) (g.p23 6) *
      tensor 1 (frame (g.v2 6)) (y g.y6) *
      slab quarter (g.p13 4) (g.p23 5) := by
  have h₆ : word (interactions g false 6) = slab quarter (g.p13 4) (g.p23 5) :=
    slab_eval quarter (g.p13 4) (g.p23 5)
  have h₇ : word (interactions g false 7) = slab oneC (g.p13 5) (g.p23 6) :=
    slab_without_12 (g.p13 5) (g.p23 6)
  have h₈ : word (interactions g false 8) = slab (g.p12 5) (g.p13 6) (g.p23 7) :=
    slab_eval (g.p12 5) (g.p13 6) (g.p23 7)
  have hI₆ : spinGate (first g 6) = 1 := id_eval
  have hI₇ : spinGate (first g 7) = 1 := id_eval
  have hI₈ : spinGate (first g 8) = frame (rotY g.outY) * rotZ g.outZ := by
    rw [advance_eq]
    exact packet_eval _
  simp only [leftChunk,slice,word_append,word_one,local_split,h₆,h₇,h₈,
    hI₆,hI₇,hI₈,front_back,Matrix.mul_assoc]
  rfl

def left_params (f u v w : Full) (α β t b c d e h k y z : Circle) : Native where
  in1 := rotY oneC
  mid3 := rotY oneC
  out2 := f
  out3 := u
  v2 := ![rotY oneC,rotY oneC,rotY oneC,rotY oneC,rotY oneC,rotY oneC,w,v]
  v3 := fun _ => rotY oneC
  outY := α
  outZ := β
  y6 := k
  y7 := h
  p12 := ![oneC,oneC,oneC,oneC,oneC,t]
  p13 := ![oneC,oneC,oneC,oneC,d,b,y]
  p23 := ![oneC,oneC,oneC,oneC,oneC,e,c,z]

theorem front_tensor (A B C D' : M) :
    front A * tensor B C D' = tensor (A * B) C D' := by
  rw [front,tensor,tensor,← mul_kronecker_mul,Matrix.one_mul]

theorem left_raw {X Y : D} (h : TripleLeft X Y) (α β : Circle) :
    ∃ (g : Native) (x y : Full),
      leftChunk g * back (localPair x y) =
      front (frame (rotY α)) * front (rotZ β) * ctrl X Y := by
  obtain ⟨F,U,V,W,X₀,X₁,u,v,w,a,b,c,d,h,k,f,hF,hU,hV,hW,h₀,h₁,he⟩ := h
  obtain ⟨F',rfl⟩ := frame_of_su hF
  obtain ⟨U',rfl⟩ := frame_of_su hU
  obtain ⟨V',rfl⟩ := frame_of_su hV
  obtain ⟨W',rfl⟩ := frame_of_su hW
  obtain ⟨x,rfl⟩ := frame_of_su h₀
  obtain ⟨y,rfl⟩ := frame_of_su h₁
  refine ⟨left_params F' U' V' W' α (times β u) w b c d f h k v a,x,y,?_⟩
  rw [left_expansion,he]
  simp only [← Matrix.mul_assoc,front_mul,front_tensor]
  rw [Matrix.mul_assoc (frame (rotY α)) (rotZ β),rotZ_mul]
  rfl

/-- Absorb the front Z phase from the center template into the final local gate. -/
theorem left_emit {X Y : D} (h : Sectors.TripleLeft X Y) (p w : Circle) :
    ∃ (g : Native) (x y : Full),
      leftChunk g * back (localPair x y) * front (rotZ imaginary) =
      front (frame (rotY w)) * front (rotZ p) * ctrl X Y := by
  obtain ⟨g,x,y,he⟩ := left_raw h w (times p (Reconstruct.flip imaginary))
  have comm : ctrl X Y * front (rotZ imaginary) = front (rotZ imaginary) * ctrl X Y :=
    (z_ctrl imaginary X Y).2.trans (z_ctrl imaginary X Y).1.symm
  refine ⟨g,x,y,?_⟩
  rw [he,Matrix.mul_assoc _ (ctrl X Y),comm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (front (rotZ _)) (front (rotZ imaginary)),
    front_mul,← rotZ_mul,Matrix.mul_assoc (rotZ p),rotZ_inverse,Matrix.mul_one]

end SU8.ExteriorPhase
