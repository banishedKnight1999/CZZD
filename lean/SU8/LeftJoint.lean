import SU8.MarkCartan
import SU8.SymPair
import SU8.LeftConjugate
import SU8.SectorLayer

/-! # The left relative marker and the two common local factors
The shared diagonal phase is chosen before the spectator meridian. -/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.LeftBorder SU8.Sectors
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.LeftFull

theorem absorb {X Y : D} {L₀ L₁ R₀ R₁ : M}
    (hl : L₀ ∈ SU B) (hl' : L₁ ∈ SU B) (hr : R₀ ∈ SU B) (hr' : R₁ ∈ SU B)
    (ht : TripleLeft X Y) :
    TripleLeft ((L₀ ⊗ₖ L₁) * X * (R₀ ⊗ₖ R₁)) ((L₀ ⊗ₖ L₁) * Y * (R₀ ⊗ₖ R₁)) := by
  obtain ⟨F,U,V,W,X₀,X₁,u,v,w,a,b,c,d,h,k,f,hF,hU,hV,hW,h₀,h₁,he⟩ := ht
  refine ⟨_,_,_,_,_,_,u,v,w,a,b,c,d,h,k,f,su_mul hl hF,su_mul hl' hU,hV,hW,
    su_mul h₀ hr,su_mul h₁ hr',?_⟩
  rw [← ctrl_mul,← ctrl_mul,← back_ctrl,← back_ctrl,he]
  change tensor 1 L₀ L₁ * _ * tensor 1 R₀ R₁ = _
  simp only [← Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [tensor_mul,Matrix.one_mul]

theorem relative {X Y : M4} :
    pairGate (Y * Xᴴ) = pairGate Y * (pairGate X)ᴴ := by
  rw [pairGate,pairGate,pairGate,conjTranspose_submatrix,submatrix_mul_equiv]

theorem first_pair {X Y : M4} (h₀ : pairGate X ∈ SU P) (h₁ : pairGate Y ∈ SU P)
    (hf : F AxisTheorem.generators (Y * Xᴴ) = 0) :
    ∃ v : Circle, ∀ η : Circle, ∃ (ξ r t a : Circle) (A : Pair) (e : Circle)
      (L₀ L₁ R₀ R₁ : Single), A ∈ SU P ∧
      L₀ ∈ SU B ∧ L₁ ∈ SU B ∧ R₀ ∈ SU B ∧ R₁ ∈ SU B ∧
      pairGate X * zz2 v * (twist ξ η r t a)ᴴ = (L₀ ⊗ₖ L₁) * A * (R₀ ⊗ₖ R₁) ∧
      pairGate Y * zz2 v * (twist ξ η r t a)ᴴ =
        (L₀ ⊗ₖ L₁) * ((y e ⊗ₖ (1:Single)) * (Aᵀ)ᴴ) * (R₀ ⊗ₖ R₁) := by
  have hu : pairGate (Y * Xᴴ) ∈ SU P := by
    rw [relative]
    exact su_mul h₁ (su_adj h₀)
  obtain ⟨A,B',C,D',x,y',z,ha,hb,hc,hd,he⟩ := signed_cartan _ hu
  obtain ⟨r,_,hr,hm⟩ := MarkCartan.marker_cases ha hb hc hd he hf
  have hq : pairGate Y = (A ⊗ₖ B') * central x y' z * (C ⊗ₖ D') * pairGate X := by
    rw [← he,relative,Matrix.mul_assoc,show (pairGate X)ᴴ * pairGate X = 1 from un_of_su h₀,
      Matrix.mul_one]
  obtain ⟨F₀,F₁,h0,h1,hs,hk⟩ := SymPair.symmetric_pair ha hb hc hd hr hm hq
  exact left_pair h₀ h₁ h0 h1 hs hk

/-- Isolate the sector synthesis from the local factors of (7.12). -/
theorem from_sectors (synthesize : ∀ (A : D) (e : Circle), A ∈ SU P →
      TripleLeft A ((y e ⊗ₖ (1:M)) * (Aᵀ)ᴴ))
    {X Y : M4} (h₀ : pairGate X ∈ SU P) (h₁ : pairGate Y ∈ SU P)
    (hf : F AxisTheorem.generators (Y * Xᴴ) = 0) :
    ∃ v : Circle, ∀ η : Circle, ∃ ξ r t a : Circle,
      TripleLeft (pairGate X * zz2 v * (twist ξ η r t a)ᴴ)
        (pairGate Y * zz2 v * (twist ξ η r t a)ᴴ) := by
  obtain ⟨v,hv⟩ := first_pair h₀ h₁ hf
  refine ⟨v,fun η => ?_⟩
  obtain ⟨ξ,r,t,a,A,e,L₀,L₁,R₀,R₁,hA,hL,hL',hR,hR',hx,hy⟩ := hv η
  refine ⟨ξ,r,t,a,?_⟩
  rw [hx,hy]
  exact absorb hL hL' hR hR' (synthesize A e hA)

end SU8.LeftFull
