import SU8.RightClosed
import SU8.RightInner
import SU8.LastBlock
import SU8.RightCommon
import SU8.RightAlignment
import SU8.OutsideDef

/-! Assemble the three right layers. Their first boundary meridian can be
chosen after the other one has been committed. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightPlane SU8.Sectors SU8.RightLayers
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightJoin

def realizable (R S : D) : Prop :=
  ∃ η : Circle, ∀ ξ : Circle, ∃ (s w b : Circle) (l m n : Layer) (X Y : M),
    n.y=oneC ∧ X ∈ SU B ∧ Y ∈ SU B ∧
    (twist ξ η s w b)ᴴ * R = (X ⊗ₖ Y) * n.pos * m.pos * l.pos ∧
    (twist ξ η s w b)ᴴ * S = (X ⊗ₖ Y) * n.neg * m.neg * l.neg

theorem from_tilt {U W : D} {b v d w : M} {c s : ℝ} (l m : Layer)
    (hw : W ∈ SU P) (hb : Axis b) (hv : Vec v) (hd : Axis d) (hw' : Vec w)
    (ho : trace (v*d) = 0) (hc : c^2+s^2=1)
    (he : U = W * (RightTilt.turn c s b ⊗ₖ (1:M)))
    (hk : W * (b ⊗ₖ (1:M)) * Wᴴ = (v ⊗ₖ (1:M)) + d ⊗ₖ w) :
    realizable (U * (m.pos * l.pos)) (W * (m.neg * l.neg)) := by
  have hu := un_of_su hw
  have hn := (hu.mul (LastBlock.f_unit hb)).mul hu.adj
  unfold LastBlock.first at hn
  rw [hk] at hn
  obtain ⟨η,hη⟩ := common_meridian hv hd hw' ho hn
  refine ⟨η,fun ξ => ?_⟩
  obtain ⟨r,t,z,a,ha,h⟩ := hη ξ
  let E := twist ξ η r t z
  have hr : Eᴴ * W * (b ⊗ₖ (1:M)) * (Eᴴ * W)ᴴ = a ⊗ₖ (1:M) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Eᴴ W,Matrix.mul_assoc Eᴴ,hk]
    exact h
  have hE : E ∈ SU P := LeftBorder.su_twist _ _ _ _ _
  obtain ⟨n,X,Y,h0,hx,hy,hp,hm⟩ := LastBlock.third (su_mul (su_adj hE) hw) ha hb hr hc
  refine ⟨r,t,z,l,m,n,X,Y,h0,hx,hy,?_,?_⟩
  · rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,← hp]
    simp only [LastBlock.first,E,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc,← hm]
    simp only [E,Matrix.mul_assoc]


theorem regular {R S : D} (hr : R ∈ SU P) (hs : S ∈ SU P)
    (hg : RightAlignment.good (Rᴴ*S)) : realizable R S := by
  obtain ⟨l,m,U,W,b,v,d,w,c,s,_,hw,hb,hv,hd,hw',ho,hc,he,hk,hR,hS⟩ := right_inner hr hs hg
  rw [← hR,← hS]
  exact from_tilt l m hw hb hv hd hw' ho hc he hk

/-- Only the first input need change. -/
theorem perturb {R S : D} (hr : R ∈ SU P) (hs : S ∈ SU P) :
    ∃ Y : ℕ → D, Filter.Tendsto Y Filter.atTop (nhds R) ∧
      ∀ i, realizable (Y i) S := by
  letI : FirstCountableTopology Pair :=
    inferInstanceAs (FirstCountableTopology (P → P → ℂ))
  obtain ⟨Z,hZ,h⟩ := mem_closure_iff_seq_limit.mp
    (RightAlignment.global _ (su_mul (su_adj hr) hs))
  have e : S * (Rᴴ * S)ᴴ = R := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        (un_of_su hs).right,Matrix.one_mul]
  have f : Continuous (fun A : D => S*Aᴴ) := continuous_const.matrix_mul continuous_id.matrix_conjTranspose
  refine ⟨fun i => S * (Z i)ᴴ,?_,fun i => ?_⟩
  · have ht := (f.tendsto _).comp h
    rw [e] at ht
    exact ht
  · apply regular (su_mul hs (su_adj (hZ i).1)) hs
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      show Sᴴ*S=1 from un_of_su hs,Matrix.mul_one]
    exact (hZ i).2


/-- Close the image of the first two layers before choosing either
meridian. This preserves all three layers for the unperturbed target. -/
theorem all_pairs {R S : D} (hr : R ∈ SU P) (hs : S ∈ SU P) : realizable R S := by
  obtain ⟨l,m,U,W,b,v,d,w,c,s,_,hw,hb,hv,hd,hw',ho,hc,he,hk,hR,hS⟩ := right_inner_all hr hs
  rw [← hR,← hS]
  exact from_tilt l m hw hb hv hd hw' ho hc he hk

theorem complete : ExteriorPhase.Right := by
  intro R S hr hs v
  have h := su_adj (LeftBorder.zzSU v)
  obtain ⟨η,hη⟩ := all_pairs (su_mul h hr) (su_mul h hs)
  refine ⟨η,fun ξ => ?_⟩
  obtain ⟨r,t,z,l,m,n,X,Y,hn,hx,hy,h0,h1⟩ := hη ξ
  refine ⟨r,t,z,l,m,n,X,Y,hn,hx,hy,?_,?_⟩
  · rw [Matrix.mul_assoc,h0]
  · rw [Matrix.mul_assoc,h1]

end SU8.RightJoin
