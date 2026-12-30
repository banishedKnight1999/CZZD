import SU8.SectorPhaseLift

/-! The two seventh-layer control angles make both relative
matrices symmetric. In the local real basis the axis of this rotation is Z. -/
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
def symAngle (U : Single) := GateRun.double (U 0 1).re (U 0 1).im

theorem symAngle_ok (h : U ∈ SU B) :
    let z := rotZ (symAngle U)
    (zᴴ * U * z)ᵀ = zᴴ * U * z := by
  have t := GateRun.double_zero (U 0 1).re (U 0 1).im
  simp only [Complex.mul_re,Complex.mul_im] at t
  apply sym_of_re (su_mul (su_mul (su_adj (su_z _)) h) (su_z _))
  simp [symAngle,z_adjoint,rotZ,Reconstruct.flip,pick,mul_diagonal,diagonal_mul,Complex.star_def]
  linear_combination t

def beta (U V : Single) := symAngle (Uᴴ * V)
def left (U V : Single) := U * rotZ (beta U V)
def right (U V : Single) := V * rotZ (beta U V)
def correction (U V : Single) := symAngle ((left U V)ᴴ * bar (right U V))
def n0 (U V : Single) := left U V * rotZ (correction U V)
def n1 (U V : Single) := right U V * (rotZ (correction U V))ᴴ
def n2 (U V : Single) := bar (right U V) * rotZ (correction U V)
def relB (U V : Single) := (n0 U V)ᴴ * n1 U V
def relC (U V : Single) := (n0 U V)ᴴ * n2 U V

structure Joint (U V : Single) : Prop where
  first : n0 U V ∈ SU B
  b : relB U V ∈ SU B
  c : relC U V ∈ SU B
  sb : (relB U V)ᵀ=relB U V
  sc : (relC U V)ᵀ=relC U V
  last : n2 U V * relB U V = bar (n0 U V)
  commute : relB U V * relC U V = relC U V * relB U V

theorem aligned (a : U ∈ SU B) (b : V ∈ SU B) : Joint U V := by
  have l : left U V ∈ SU B := su_mul a (su_z _)
  have g : right U V ∈ SU B := su_mul b (su_z _)
  have r : ((left U V)ᴴ * right U V)ᵀ = (left U V)ᴴ * right U V := by
    simpa only [left,right,beta,conjTranspose_mul,Matrix.mul_assoc] using
      symAngle_ok (su_mul (su_adj a) b)
  have p : (relB U V)ᵀ = relB U V := by
    simpa only [relB,n0,n1,conjTranspose_mul,Matrix.mul_assoc] using
      z_sandwich_sym r (correction U V)
  have q : (relC U V)ᵀ = relC U V := by
    simpa only [relC,n0,n2,correction,conjTranspose_mul,Matrix.mul_assoc] using
      symAngle_ok (su_mul (su_adj l) (bar_su g))
  have t := last_sector (un_of_su g) r (correction U V)
  have f := su_mul l (su_z (correction U V))
  exact ⟨f,su_mul (su_adj f) (su_mul g (su_adj (su_z _))),
    su_mul (su_adj f) (su_mul (bar_su g) (su_z _)),p,q,t,
    relative_commute (A:=n0 U V) (B':=n1 U V) (C:=n2 U V) p q t⟩

end SU8.FinalSectors
