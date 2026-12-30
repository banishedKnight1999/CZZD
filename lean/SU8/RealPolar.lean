import SU8.RealMarker

/-! The scaled trace formulas recover the real polar parameters.
For q > 0 the positive radical, including a zero linear coefficient,
is equivalent to the signed physical test. -/
open Matrix SU8.PolarPolynomial SU8.PolarFactors SU8.ScaledGram SU8.RotatedBlocks
open SU8.Marker
open scoped ComplexConjugate
noncomputable section
namespace SU8.RealMarker
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {K : M4} {s q ω W : ℂ} {d : Split ℂ}

theorem trace_real {A : M4} (ha : Aᴴ = A) : (A.trace.re:ℂ) = A.trace := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,← trace_conjTranspose,ha]

theorem parameters (h : (Kᴴ*K).trace = 2*s)
    (k : ((Kᴴ*K)*(Kᴴ*K)).trace = 2*s^2-4*q) :
    s = (Polar.s K:ℂ) ∧ q = (Polar.q K:ℂ) := by
  have he : (Kᴴ*K)ᴴ = Kᴴ*K := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have ef : ((Kᴴ*K)*(Kᴴ*K))ᴴ = (Kᴴ*K)*(Kᴴ*K) := by rw [conjTranspose_mul,he]
  have hs : s = (Polar.s K:ℂ) := by
    rw [Polar.s,Polar.D,Complex.ofReal_div,trace_real he,h,Complex.ofReal_ofNat];ring
  refine ⟨hs,?_⟩
  rw [Polar.q,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,← hs,
    Complex.ofReal_div,Polar.D,sq (Kᴴ*K),trace_real ef,k]
  push_cast
  ring

theorem params (hw : ω^2 = W) (ha : lower d (-ω) = (lower d ω)ᴴ) :
    total d W = (Polar.s (lower d ω):ℂ) ∧ pair d W = (Polar.q (lower d ω):ℂ) := by
  have e := gram_traces d.k₀ d.k₁ hw
  apply parameters
  · rw [← ha];exact e.1
  · rw [← ha];exact e.2

def report (d : Split ℂ) (W : ℂ) := terms W (SpinChart.generators Complex.I)
  (SpinChart.generators (-Complex.I)) d

private theorem cancel_scale (ω x y : ℂ)
    (h : (scale ℂ^4)^3 * x = (ω*scale ℂ^4)^3 * y) : x = ω^3 * y := by
  rw [mul_pow ω,mul_comm (ω^3),mul_assoc] at h
  exact mul_left_cancel₀ (by norm_num [scale] : (scale ℂ^4)^3 ≠ 0) h

attribute [local irreducible] observe terms lower total pair Marker.F

theorem identity (hw : ω^2 = W) (ha : lower d (-ω) = (lower d ω)ᴴ)
    {r : ℝ} (hr : r^2 = Polar.q (lower d ω)) :
    (F axes (Polar.L (lower d ω) r):ℂ) =
      ω^3*((report d W).p₀ + (r:ℂ)*(report d W).p₁) := by
  obtain ⟨hs,hq⟩ := params hw ha
  have hd : (r:ℂ)^2 = pair d W := by rw [hq,← Complex.ofReal_pow,hr]
  have e := read_polar (by norm_num : (1/2:ℂ)*2 = 1) hw Complex.I hd
  dsimp only at e
  rw [ha,hs,at_L] at e
  unfold report
  exact cancel_scale ω _ _ e

theorem positive {a b r : ℝ} (hr : 0 < r) :
    a^2-r^2*b^2 = 0 ∧ a*b ≤ 0 ↔ a+r*b = 0 := by
  constructor
  · rintro ⟨h,k⟩
    by_contra ha
    have hh : a = r*b := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (a+r*b)*(a-r*b) = 0 by linear_combination h)).resolve_left ha)
    rw [hh,mul_assoc,← sq] at k
    have hn : b ≠ 0 := fun e => ha (by rw [hh,e];ring)
    exact not_lt.mpr k (mul_pos hr (sq_pos_of_ne_zero hn))
  · intro h
    rw [eq_neg_of_add_eq_zero_left h]
    constructor
    · ring
    · rw [neg_mul,mul_assoc,← sq];exact neg_nonpos.mpr (by positivity)

theorem pass_iff (K : M4) {r : ℝ} (hr : r^2 = Polar.q K) (hp : 0 < r) :
    Physical.Pass axes K ↔ F axes (Polar.L K r) = 0 := by
  rw [Physical.Pass,← Polar.reduction axes K hr,← positive hp,Polar.squared,← hr]
  simp only [sq_pos_of_pos hp,and_true]

end SU8.RealMarker
