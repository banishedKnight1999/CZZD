import SU8.PolarComponents
import SU8.BalancedBlocks
import SU8.SeriesMarker

/-! The same scalar factor relates both radical evaluations to
the integral marker. It is a unit at every exceptional fibre. -/
open Matrix SU8.SpinChart SU8.PolarPolynomial SU8.ScaledGram SU8.RotatedBlocks
open SU8.BranchSeries SU8.ExteriorPair
noncomputable section
namespace SU8.PolarFactors
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R] {q ρ ω W a : R} {d : Split R}

def observe (a i : R) (K J : M 4 R) (s ρ : R) :=
  (symAt a (N i (L K J s ρ)) (N i (L J K s ρ))).det

theorem read_polar (h : a*2 = 1) (hw : ω^2 = W) (i : R) (hr : ρ^2 = pair d W) :
    let v := terms W (generators i) (generators (-i)) d
    observe a i (lower d ω) (lower d (-ω)) (total d W) ρ =
    (ω*scale R^4)^3 * (v.p₀ + ρ * v.p₁) := by
  have hn : (-ω)^2 = W := by rw [neg_sq,hw]
  have he : L (component (-ω) d.k₀ d.k₁) (component ω d.k₀ d.k₁) (total d W) ρ =
      component (-ω)
        (polar₀ W (total d W) d.k₀ d.k₁ (gram₀ W d.k₀ d.k₁) (gram₁ d.k₀ d.k₁) + ρ • d.k₀)
        (polar₁ (total d W) d.k₀ d.k₁ (gram₀ W d.k₀ d.k₁) (gram₁ d.k₀ d.k₁) + ρ • d.k₁) := by
    simpa only [neg_neg] using L_parts hn (total d W) ρ d.k₀ d.k₁
  dsimp only [observe,lower,N]
  rw [he,L_parts hw,determinant h hw]
  exact congrArg ((ω*scale R^4)^3 * ·) (eval_marker hr W _ _ _ _ _ _).symm

theorem unit_factor {ω : S} (hn : at0 ω ≠ 0) :
    at0 ((ω*scale S^4)^3) ≠ 0 := by
  rw [map_pow,map_mul,map_pow,scale,map_ofNat]
  exact pow_ne_zero _ (mul_ne_zero hn (by norm_num))

theorem as_sheet {d : Split S} {ω m W : S} (e : Balanced d W ω m)
    (hq : pair d W ≠ 0) (hd : disc (total d W) (pair d W) ≠ 0) :
    Sheet (lower d ω) (lower d (-ω)) (total d W) (pair d W) :=
  ⟨e.laws.1,e.laws.2,hq,hd⟩

end SU8.PolarFactors
