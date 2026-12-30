import SU8.ComputedEnds
import SU8.SectorFull

/-! Project the complex diagonal-block equation onto its first
coefficient. The equal row norms make the orthogonal component vanish.
If the local term is zero, the angle is zero. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
def balance (u v : ℂ) :=
  if u=0 then oneC else GateRun.double (Complex.normSq u) (conj u * v).re
def balanceAt (a b : ℂ) := balance (a+b) (Complex.I*(b-a))

theorem scalar_solve {u v : ℂ} (t : (conj u * v).im=0) :
    u * (re2 (balance u v):ℂ) + v * (im2 (balance u v):ℂ) = 0 := by
  by_cases h : u = 0
  · simp [h,balance,oneC,im2]
  have z : Complex.normSq u * re2 (balance u v) + (conj u*v).re * im2 (balance u v)=0 := by
    rw [balance,if_neg h]
    exact GateRun.double_zero _ _
  apply mul_left_cancel₀ (show conj u ≠ 0 by simpa using h)
  have a : ((conj u*v).re:ℂ) = conj u*v := Complex.ext rfl t.symm
  rw [mul_zero,mul_add,← mul_assoc,← mul_assoc,← Complex.normSq_eq_conj_mul_self,
    ← a,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,z,Complex.ofReal_zero]

theorem balance_ok {a b : ℂ} (h : ‖a‖ = ‖-b‖) :
    let z := balanceAt a b
    conj z.val * a * conj z.val = z.val * (-b) * z.val := by
  rw [norm_neg] at h
  have t : (conj (a+b) * (Complex.I*(b-a))).im=0 := by
    have w : Complex.normSq a = Complex.normSq b := by rw [← Complex.sq_norm,← Complex.sq_norm,h]
    simp [Complex.normSq_apply] at w
    simp
    linarith
  let z := balanceAt a b
  have k : (a+b) * (re2 z:ℂ) + Complex.I * (b-a) * (im2 z:ℂ) = 0 := scalar_solve t
  have e : (re2 z:ℂ)+(im2 z:ℂ)*Complex.I = z.val*z.val := Complex.re_add_im _
  have f := congrArg (starRingEnd ℂ) e
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at f
  change conj z.val * a * conj z.val = z.val * (-b) * z.val
  linear_combination k - b*e - a*f

theorem balance_cost {a b : Samples → ℂ} (p : Ok live a) (q : Ok live b) :
    Ok live (fun d => balanceAt (a d) (b d)) := by
  have u := p.add q
  have v := (Ok.I live).mul (q.sub p)
  exact Ok.branch (u.eq (Ok.zero live ℂ)) (Ok.oneC live)
    (GateRun.double_cost u.ns (u.conj.mul v).re)

end SU8.ControlledBasis
