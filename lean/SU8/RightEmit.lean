import SU8.RightLayers
import SU8.ExteriorPhase

/-!
Emit the right triple in the temporal slots of the native word.
The missing 13 interaction is enforced in slot 3, and the front phase
introduced by the middle two layers is absorbed at time zero.
-/
open Matrix SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge SU8.Sectors SU8.RightLayers
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.ExteriorPhase

theorem slab_without_13 (a c : Circle) :
    word [edge e12 a,edge e23 c] = slab a oneC c := by
  rw [← slab_eval]
  simp only [word,one_edge,Matrix.one_mul,Matrix.mul_one]

theorem right_expansion (g : Native) :
    rightChunk g =
      slab (g.p12 2) oneC (g.p23 2) *
      back (frame (g.v2 2) ⊗ₖ frame (g.v3 2)) *
      (slab (g.p12 1) (g.p13 1) (g.p23 1) *
       back (frame (g.v2 1) ⊗ₖ frame (g.v3 1))) *
      (slab (g.p12 0) (g.p13 0) (g.p23 0) *
       back (frame (g.v2 0) ⊗ₖ frame (g.v3 0))) *
      front (frame g.in1) := by
  have h₁ : word (interactions g false 1) = slab (g.p12 0) (g.p13 0) (g.p23 0) :=
    slab_eval (g.p12 0) (g.p13 0) (g.p23 0)
  have h₂ : word (interactions g false 2) = slab (g.p12 1) (g.p13 1) (g.p23 1) :=
    slab_eval (g.p12 1) (g.p13 1) (g.p23 1)
  have h₃ : word (interactions g false 3) = slab (g.p12 2) oneC (g.p23 2) :=
    slab_without_13 (g.p12 2) (g.p23 2)
  have hI₀ : spinGate (first g 0) = frame g.in1 := packet_eval _
  have hI₁ : spinGate (first g 1) = 1 := id_eval
  have hI₂ : spinGate (first g 2) = 1 := id_eval
  have h₀ := back_front (frame g.in1) (spectators g 0)
  rw [rightChunk,program,program,program]
  simp only [slice,word_append,word_one,local_split,h₁,h₂,h₃,hI₀,hI₁,hI₂,
    front_one,Matrix.one_mul,← h₀,Matrix.mul_assoc]
  rfl

theorem layer_ctrl (l : Layer) :
    slab l.x l.y l.z * back (l.a ⊗ₖ l.b) = ctrl l.pos l.neg := by
  rw [slab,spectator_comm,dual,back_ctrl,ctrl_mul,back_ctrl,ctrl_mul]
  rfl

def right_params (l m n : Layer) (a b c d e f v : Full) : Native where
  in1 := v
  mid3 := rotY oneC
  out2 := rotY oneC
  out3 := rotY oneC
  v2 := ![a,c,e,rotY oneC,rotY oneC,rotY oneC,rotY oneC,rotY oneC]
  v3 := ![b,d,f,rotY oneC,rotY oneC]
  outY := oneC
  outZ := oneC
  y6 := oneC
  y7 := oneC
  p12 := ![l.x,m.x,n.x,oneC,oneC,oneC]
  p13 := ![l.y,m.y,oneC,oneC,oneC,oneC,oneC]
  p23 := ![l.z,m.z,n.z,oneC,oneC,oneC,oneC,oneC]

theorem right_raw (l m n : Layer) (h : n.y = oneC) (v : Full) :
    ∃ g : Native, rightChunk g =
      ctrl (n.pos*m.pos*l.pos) (n.neg*m.neg*l.neg) * front (frame v) := by
  obtain ⟨a,ha⟩ := frame_of_su l.ha
  obtain ⟨b,hb⟩ := frame_of_su l.hb
  obtain ⟨c,hc⟩ := frame_of_su m.ha
  obtain ⟨d,hd⟩ := frame_of_su m.hb
  obtain ⟨e,he⟩ := frame_of_su n.ha
  obtain ⟨f,hf⟩ := frame_of_su n.hb
  refine ⟨right_params l m n a b c d e f v,?_⟩
  rw [right_expansion]
  change slab n.x oneC n.z * back (frame e ⊗ₖ frame f) *
      (slab m.x m.y m.z * back (frame c ⊗ₖ frame d)) *
      (slab l.x l.y l.z * back (frame a ⊗ₖ frame b)) * front (frame v) = _
  rw [ha,hb,hc,hd,he,hf,← h,layer_ctrl,layer_ctrl,layer_ctrl,ctrl_mul,ctrl_mul]

theorem right_emit (l m n : Layer) (h : n.y = oneC) (X Y : M) (hx : X ∈ SU B)
    (hy : Y ∈ SU B) (q : Circle) (v : Full) :
    ∃ (g : Native) (x y : Full), front (rotZ quarter) * back (localPair x y) * rightChunk g =
      ctrl ((X ⊗ₖ Y) * n.pos * m.pos * l.pos) ((X ⊗ₖ Y) * n.neg * m.neg * l.neg) *
        front (rotZ q) * front (frame v) := by
  obtain ⟨x,rfl⟩ := frame_of_su hx
  obtain ⟨y,rfl⟩ := frame_of_su hy
  obtain ⟨u,hu⟩ := frame_of_su ((SU B).mul_mem
    ((SU B).mul_mem (su_z (Reconstruct.flip quarter)) (su_z q)) (su_frame v))
  obtain ⟨g,hg⟩ := right_raw l m n h u
  refine ⟨g,x,y,?_⟩
  let C := (frame x ⊗ₖ frame y) * (n.pos*m.pos*l.pos)
  let D := (frame x ⊗ₖ frame y) * (n.neg*m.neg*l.neg)
  have he := (z_ctrl quarter C D).1.trans (z_ctrl quarter C D).2.symm
  rw [hg,hu,Matrix.mul_assoc,← Matrix.mul_assoc (back _),back_ctrl,localPair,ctrl_mul,
    ← Matrix.mul_assoc,he,Matrix.mul_assoc _ (front (rotZ quarter)),front_mul,
    ← Matrix.mul_assoc (rotZ quarter),← Matrix.mul_assoc (rotZ quarter),
    rotZ_cancel,Matrix.one_mul,← front_mul]
  simp only [C,D,Matrix.mul_assoc]

end SU8.ExteriorPhase
