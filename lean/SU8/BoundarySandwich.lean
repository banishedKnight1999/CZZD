import SU8.RemoveImaginary

/-! Expand the boundary rotation on both sides. Under the two
scalar equations, the resulting matrix is Hermitian and traceless. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
def recoil (P' : Pair) (z : Circle) :=
  (z.val.re:ℂ) • (1:Pair) - ((z.val.im:ℂ)*Complex.I) • P'
def remain (P' H D : Pair) (z : Circle) :=
  ((z.val.re:ℂ)^2) • H - ((z.val.im:ℂ)^2) • (P' * H * P') +
    (im2 z:ℂ) • (P' * D)

variable {P' D : Pair} {w : Circle}

theorem recoil_mul (P' K : Pair) (w : Circle) :
    recoil P' w * K * recoil P' w =
    ((w.val.re:ℂ)^2) • K - ((w.val.im:ℂ)^2) • (P' * K * P') -
    (((im2 w:ℂ)/2)*Complex.I) • jordan P' K := by
  simp only [recoil,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,im2,Complex.mul_im,Complex.ofReal_add,Complex.ofReal_mul,
    jordan,smul_smul]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

theorem commute (u : P'*P'=1) (h : P'*D=D*P') (w : Circle) :
    recoil P' w * D * recoil P' w =
      (re2 w:ℂ) • D - ((im2 w:ℂ)*Complex.I) • (P'*D) := by
  rw [recoil_mul,jordan,Matrix.mul_assoc,← h,← Matrix.mul_assoc,u,Matrix.one_mul,
    re2,Complex.mul_re,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
  module

theorem eliminate (u : P'*P'=1) (h : P'*D=D*P') (e : cancels P' H D w) :
    recoil P' w * (H + Complex.I • D) * recoil P' w = remain P' H D w := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,commute u h,
    recoil_mul,e,remain]
  match_scalars <;> ring_nf
  simp [Complex.I_sq]

theorem remain_herm (a : P'ᴴ=P') (b : Hᴴ=H) (c : Dᴴ=D) (h : P'*D=D*P') (w : Circle) :
    (remain P' H D w)ᴴ = remain P' H D w := by
  simp only [remain,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,conjTranspose_mul,
    a,b,c,Complex.star_def,map_pow,Complex.conj_ofReal,h,Matrix.mul_assoc]

theorem remain_trace (a : P'*P'=1) (b : H.trace=0) (c : trace (P'*D)=0) (w : Circle) :
    trace (remain P' H D w)=0 := by
  rw [remain,trace_add,trace_sub,trace_smul,trace_smul,trace_smul,b,c,trace_mul_cycle,
    a,Matrix.one_mul,b]
  simp

end SU8.OutputBoundary
