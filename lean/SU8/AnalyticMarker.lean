import SU8.SeriesRank
import SU8.AnalyticLifts

/-! Convergence of the nonzero weight, the two polynomial factors and the signed
square root selected at a repeated eigenvalue. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.Exceptional SU8.PolarPolynomial SU8.PolarFactors

def Converges (x : S) := ∃ f, Expansion x f

theorem Converges.mul (h : Converges x) (k : Converges y) : Converges (x*y) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,a.mul b⟩

variable {d : Data} {ρ ω s i : S} {K J : M 4 S}

theorem BranchAt.prefactor (h : BranchAt d z w x u g) (e : ω^2 = square (c z+w)) :
    Converges ((ω * scale S ^ 4)^3) := by
  have h₄ : Expansion (4:S) (fun _ => 4) := by simpa using constant 4
  have ha : Expansion (scale S) (fun _ => scale ℂ) := by
    simpa only [scale,map_ofNat] using constant 1010
  have hv : Expansion (square (c z+w)) (fun v => square (z+u v)) :=
    (((constant z).add h.2.1).pow 2).add h₄
  have hn : at0 (square (c z+w)) ≠ 0 := by
    rw [square,map_add,map_pow,map_add,PowerSeries.constantCoeff_C,h.1.centre,add_zero,map_ofNat]
    exact h.1.weight
  obtain ⟨_,hω,_⟩ := hv.unit_root hn e
  exact ⟨_,(hω.mul (ha.pow 4)).pow 3⟩

theorem BranchAt.marker (h : BranchAt d z w x u g) (hf : Expansion ρ f) :
    Converges (d.factor z w x ρ) := by
  have k (p : B) := h.2.1.curve h.2.2.1 z p
  exact ⟨_,(k d.p₀).add (hf.mul (k d.p₁))⟩

theorem Regular.chosen (h : Regular d z x g) (o : Sheet K J s (curve d.q z t x))
    (hi : i^2 = -1) (hd : at0 (s^2-4*curve d.q z t x) = 0) :
    ∃ ρ f, ρ^2 = curve d.q z t x ∧ Expansion ρ f ∧ f 0 = -at0 s / 2 ∧
      (∀ᶠ v in 𝓝 0, f v^2 = qValue d z g v) ∧ RegularMarker (test i K J s ρ) 0 := by
  obtain ⟨y,he,h₀,hk⟩ := o.at_E hi h.nonzero hd
  obtain ⟨f,hf,_,e,a⟩ := h.roots y he
  exact ⟨y,f,he,hf,e.trans h₀,a,hk⟩

end SU8.Holomorphic
