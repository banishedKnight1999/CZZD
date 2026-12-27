import SU8.RightInner
import SU8.RightAlignment
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

/-! Close the image at the second layer, before choosing the outer
boundary. This keeps the meridian quantifiers in their original order,
including when the two compressed Gram matrices coincide. -/
open SU8.RightPlane SU8.RightTilt

abbrev Enc := Full × Full × Circle × Circle × Circle
abbrev Pack := Enc × Enc × Full

def unpack (p : Enc) : Layer :=
  ⟨frame p.1,frame p.2.1,Sectors.su_frame _,Sectors.su_frame _,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩

theorem encode (l : Layer) : ∃ p : Enc, unpack p = l := by
  obtain ⟨A,B',ha,hb,x,y,z⟩ := l
  obtain ⟨u,rfl⟩ := Sectors.frame_of_su ha
  obtain ⟨v,rfl⟩ := Sectors.frame_of_su hb
  exact ⟨(u,v,x,y,z),rfl⟩

def pos2 (p : Pack) := (unpack p.2.1).pos * (unpack p.1).pos
def neg2 (p : Pack) := (unpack p.2.1).neg * (unpack p.1).neg
def relative (p : Pack) := (pos2 p)ᴴ * (frame p.2.2 ⊗ₖ (1:Single)) * neg2 p
def trspin (U : Pair) := (trace (U * dual U)).im
def feasible (S : Pair) : Set Pack :=
  {p | (frame p.2.2).trace = 0 ∧ trspin (neg2 p * Sᴴ) = 0}

attribute [local fun_prop] Complex.continuous_conj

theorem z_cont : Continuous rotZ := by
  apply continuous_matrix
  intro i j
  simp only [rotZ,diagonal_apply,pick,Complex.star_def]
  split_ifs <;> fun_prop

theorem zz_cont : Continuous zz2 := by
  apply continuous_matrix
  intro i j
  simp only [zz2,diagonal_apply]
  split_ifs <;> fun_prop

theorem flip_cont : Continuous Reconstruct.flip := by
  unfold Reconstruct.flip
  fun_prop

theorem tens_cont {X : Type} [TopologicalSpace X] {U V : X → Single}
    (hu : Continuous U) (hv : Continuous V) :
    Continuous (fun p => U p ⊗ₖ V p) := by
  apply continuous_matrix
  intro i j
  exact (hu.matrix_elem i.1 j.1).mul (hv.matrix_elem i.2 j.2)

theorem plus_cont : Continuous (fun p => (unpack p).pos) := by
  simp only [unpack,Layer.pos]
  apply Continuous.matrix_mul
  · apply Continuous.matrix_mul
    · apply tens_cont <;> apply z_cont.comp <;> fun_prop
    · apply zz_cont.comp;fun_prop
  · apply tens_cont <;> apply continuous_frame.comp <;> fun_prop

theorem minus_cont : Continuous (fun p => (unpack p).neg) := by
  simp only [unpack,Layer.neg]
  apply Continuous.matrix_mul
  · apply Continuous.matrix_mul
    · apply tens_cont <;> apply z_cont.comp <;> apply flip_cont.comp <;> fun_prop
    · apply zz_cont.comp;fun_prop
  · apply tens_cont <;> apply continuous_frame.comp <;> fun_prop


theorem c_pos : Continuous pos2 := by
  exact (plus_cont.comp (continuous_fst.comp continuous_snd)).matrix_mul
    (plus_cont.comp continuous_fst)
theorem c_neg : Continuous neg2 := by
  exact (minus_cont.comp (continuous_fst.comp continuous_snd)).matrix_mul
    (minus_cont.comp continuous_fst)

theorem c_trspin : Continuous trspin := by
  unfold trspin dual
  apply Complex.continuous_im.comp
  apply Continuous.matrix_trace
  apply Continuous.matrix_mul continuous_id
  apply Continuous.matrix_mul _ continuous_const
  exact continuous_const.matrix_mul continuous_id.matrix_transpose

theorem c_relative : Continuous relative := by
  unfold relative
  apply Continuous.matrix_mul _ c_neg
  apply Continuous.matrix_mul c_pos.matrix_conjTranspose
  exact tens_cont (continuous_frame.comp (continuous_snd.comp continuous_snd)) continuous_const

theorem closed_relative (S : Pair) : IsClosed (relative '' feasible S) := by
  letI := compactFull
  letI := compactCircle
  have hc : IsClosed (feasible S) :=
    (isClosed_eq (continuous_frame.comp (continuous_snd.comp continuous_snd)).matrix_trace
      continuous_const).inter (isClosed_eq
        (c_trspin.comp (c_neg.matrix_mul continuous_const)) continuous_const)
  exact (hc.isCompact.image c_relative).isClosed

theorem encoded_good {S H : Pair} (hs : S ∈ SU P) (hh : H ∈ SU P)
    (hg : RightAlignment.good H) :
    H ∈ relative '' feasible S := by
  have hr := (SU P).mul_mem hs (adj hh)
  have h : (S*Hᴴ)ᴴ * S = H := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      show Sᴴ*S=1 from uu hs,Matrix.mul_one]
  obtain ⟨l,k,U,W,Q,_,_,hq,ht,he,hz,ha,hb⟩ := right_raw hr hs (by rw [h];exact hg)
  obtain ⟨p,rfl⟩ := encode l
  obtain ⟨r,rfl⟩ := encode k
  obtain ⟨q,rfl⟩ := Sectors.frame_of_su hq
  let x : Pack := (p,r,q)
  change U*pos2 x = _ at ha
  change W*neg2 x = _ at hb
  have hm : neg2 x * Sᴴ = Wᴴ := by
    rw [← hb,conjTranspose_mul,← Matrix.mul_assoc]
    have t : Un (neg2 x) := (uu (ln _)).mul (uu (ln _))
    rw [t.right,Matrix.one_mul]
  refine ⟨x,⟨ht,?_⟩,?_⟩
  · rw [hm];exact hz
  · change (pos2 x)ᴴ * (frame q ⊗ₖ (1:Single)) * neg2 x = H
    rw [← he,← Matrix.mul_assoc,← conjTranspose_mul,ha,Matrix.mul_assoc,hb,h]


/-- A strengthened version of the relative two-layer decomposition.
This statement has no separation or regularity premise. -/
theorem right_raw_all {R S : Pair} (hr : R ∈ SU P) (hs : S ∈ SU P) :
    ∃ (l k : Layer) (U W : Pair) (Q : Single),
      U ∈ SU P ∧ W ∈ SU P ∧ Q ∈ SU B ∧ Q.trace = 0 ∧
      Uᴴ*W = Q ⊗ₖ (1:Single) ∧
      (trace (Wᴴ * (LeftBorder.J * (Wᴴ)ᵀ * LeftBorder.J))).im = 0 ∧
      U * (k.pos*l.pos) = R ∧ W * (k.neg*l.neg) = S := by
  have h := RightAlignment.global _ ((SU P).mul_mem (adj hr) hs)
  have he : Rᴴ*S ∈ relative '' feasible S :=
    closure_minimal (fun _ hh => encoded_good hs hh.1 hh.2) (closed_relative S) h
  obtain ⟨x,⟨ht,hz⟩,hf⟩ := he
  have hp : pos2 x ∈ SU P := (SU P).mul_mem (lp _) (lp _)
  have hn : neg2 x ∈ SU P := (SU P).mul_mem (ln _) (ln _)
  have hp' : (pos2 x)ᴴ * pos2 x = 1 := uu hp
  have hn' : (neg2 x)ᴴ * neg2 x = 1 := uu hn
  refine ⟨unpack x.1,unpack x.2.1,R * (pos2 x)ᴴ,S * (neg2 x)ᴴ,frame x.2.2,
    (SU P).mul_mem hr (adj hp),(SU P).mul_mem hs (adj hn),Sectors.su_frame _,ht,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Rᴴ,← hf,relative,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,(uu hp).right,Matrix.one_mul,Matrix.mul_assoc,(uu hn).right,
      Matrix.mul_one]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose];exact hz
  · change R * (pos2 x)ᴴ * pos2 x = _
    rw [Matrix.mul_assoc,hp',Matrix.mul_one]
  · change S * (neg2 x)ᴴ * neg2 x = _
    rw [Matrix.mul_assoc,hn',Matrix.mul_one]

theorem right_inner_all {R S : Pair} (hr : R ∈ SU P) (hs : S ∈ SU P)
    :
    ∃ (l k : Layer) (U W : Pair) (b v d w : Single) (c s : ℝ),
      U ∈ SU P ∧ W ∈ SU P ∧ Axis b ∧ Vec v ∧ Axis d ∧ Vec w ∧
      trace (v * d) = 0 ∧ c^2+s^2=1 ∧
      U = W * (RightTilt.turn c s b ⊗ₖ (1:Single)) ∧
      W * (b ⊗ₖ (1:Single)) * Wᴴ = (v ⊗ₖ (1:Single)) + d ⊗ₖ w ∧
      U * (k.pos*l.pos) = R ∧ W * (k.neg*l.neg) = S := by
  obtain ⟨l,k,U,W,Q,hu,hw,hq,_,he,ht,hR,hS⟩ := right_raw_all hr hs
  obtain ⟨t,b,v,d,w,c,s,hp,hm,hb,hv,hd,hw',ho,hcs,hu',hw''⟩ :=
    from_trace hu hw hq he ht
  refine ⟨l,tilted k t,_,_,b,v,d,w,c,s,hp,hm,hb,hv,hd,hw',ho,hcs,hu',hw'',?_,?_⟩
  · rw [tilted_pos,Matrix.mul_assoc ((rotZ t)ᴴ ⊗ₖ (1:Single)),Matrix.mul_assoc U,
      ← Matrix.mul_assoc (rotZ t ⊗ₖ (1:Single)),← mul_kronecker_mul,(z_unit t).right,
      Matrix.one_mul,one_kronecker_one,Matrix.one_mul,hR]
  · rw [tilted_neg,Matrix.mul_assoc (rotZ t ⊗ₖ (1:Single)),Matrix.mul_assoc W,
      ← Matrix.mul_assoc ((rotZ t)ᴴ ⊗ₖ (1:Single)),← mul_kronecker_mul,
      show (rotZ t)ᴴ*rotZ t=1 from z_unit t,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,hS]

end SU8.RightLayers
