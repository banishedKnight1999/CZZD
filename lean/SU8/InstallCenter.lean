import SU8.PairedEuler
import SU8.BoundarySlots

/-! Insert the two computed branches without changing either
outer triple. This gives equality with the corrected target. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
theorem fixed_branch (ξ r s p : Circle) :
    Branch (basis ξ r) (frame (rotY (inner r s p))) (basis ξ s)ᴴ
      (lead r s p) (trail r s p) p := by
  let u := lead r s p
  let v := trail r s p
  let k := inner r s p
  obtain ⟨ha,hb⟩ := euler_ok (rowUnit r s p)
  have erase (X t : M) (hx : X = (basis ξ r)ᴴ * t * basis ξ s) :
      basis ξ r * X * (basis ξ s)ᴴ = t := by
    have hs : basis ξ s * (basis ξ s)ᴴ = 1 := (basis_unit ξ s).right
    rw [hx,← Matrix.mul_assoc,← Matrix.mul_assoc,(basis_unit ξ r).right,
      Matrix.one_mul,Matrix.mul_assoc,hs,Matrix.mul_one]
  refine ⟨?_,?_⟩
  · have eq : rotZ u * frame (rotY k) * rotZ v = (basis ξ r)ᴴ * rotZ p * basis ξ s :=
      ha.trans (basis_row ξ r s p).symm
    simpa only [Matrix.mul_assoc] using erase _ _ eq
  · have eq : rotZ (Reconstruct.flip u) * frame (rotY k) * rotZ (Reconstruct.flip v) =
        (basis ξ r)ᴴ * rotZ (Reconstruct.flip p) * basis ξ s := by
      apply hb.trans
      rw [basis_row]
      simp [rowA,rowB,Reconstruct.flip]
    simpa only [Matrix.mul_assoc] using erase _ _ eq

variable {UL UR : Single} {Q₀ Q₁ Q₂ Q₃ : Pair} {g : Native}

def writeCenter (g : Native) (r s t w p q : Circle) :=
  install g (lead r s p) (inner r s p) (trail r s p) (lead t w q) (inner t w q) (trail t w q)

def assembled (h : Triples g UL UR Q₀ Q₁ Q₂ Q₃) (c : P → ℂ) (p q : Circle) :
    Assembly (writeCenter g h.r h.s h.t h.w p q) c UL UR Q₀ Q₁ Q₂ Q₃ p q :=
  ⟨h.v,h.EL,h.ER,h.JL,h.JR,basis h.ξ h.r,basis h.η h.t,(basis h.ξ h.s)ᴴ,(basis h.η h.w)ᴴ,
    h.v_unit,h.l_unit,h.r_unit,h.split5,h.split3,h.leftBasis,h.rightBasis,
    fixed_branch h.ξ h.r h.s p,fixed_branch h.η h.t h.w q,
    by rw [writeCenter,install_left];exact h.left,
    by rw [writeCenter,install_right];exact h.right⟩

theorem whole (h : Triples g UL UR Q₀ Q₁ Q₂ Q₃) (p q : Circle) :
    decode (Reconstruct.normalize (writeCenter g h.r h.s h.t h.w p q)) =
      front UL * ctrl Q₀ Q₁ * decode (centralCode p q) * ctrl Q₂ Q₃ * front UR := by
  let c (i : P) := quarter.val * conj (paired p q i)
  have e (i : P) : paired p q i = quarter.val * conj (c i) := by
    rw [show c i = _ from rfl,map_mul,starRingEnd_self_apply,← mul_assoc,mul_comm quarter.val,
      conj_unit,one_mul]
  rw [central_decode,middle_exact e]
  exact reconstruct e (assembled h c p q)

end SU8.Emission
