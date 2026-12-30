import SU8.LocalSquare
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The scalar power series in the order estimates are genuine convergent Taylor
expansions. Equality of the series is equivalent to equality of the analytic germs.
-/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}
def term (x : S) (v : ℂ) := fun n : ℕ => v^n * PowerSeries.coeff ℂ n x

def Expansion (x : S) (f : ℂ → ℂ) :=
  ∀ᶠ v in 𝓝 (0:ℂ), HasSum (term x v) (f v)

def series (x : S) :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => PowerSeries.coeff ℂ n x)

theorem iff_expansion :
    Expansion x f ↔ HasFPowerSeriesAt f (series x) 0 := by
  simp only [hasFPowerSeriesAt_iff,series,FormalMultilinearSeries.coeff_ofScalars,
    zero_add,smul_eq_mul,Expansion]
  rfl

theorem Expansion.analytic (h : Expansion x f) : AnalyticAt ℂ f 0 :=
  (iff_expansion.mp h).analyticAt

theorem expansion (h : AnalyticAt ℂ f 0) : ∃ x : S, Expansion x f := by
  obtain ⟨p,hp⟩ := h
  refine ⟨PowerSeries.mk p.coeff,?_⟩
  filter_upwards [hasFPowerSeriesAt_iff.mp hp] with z hz
  change HasSum (fun n => z^n * PowerSeries.coeff ℂ n (PowerSeries.mk p.coeff)) _
  simpa only [PowerSeries.coeff_mk,smul_eq_mul,zero_add] using hz

theorem Expansion.start (h : Expansion x f) : at0 x = f 0 := by
  have e : (series x).coeff 0 = f 0 := (iff_expansion.mp h).coeff_zero _
  simpa only [series,FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_zero_eq_constantCoeff] using e

theorem Expansion.unique (h : Expansion x f) (k : Expansion y g)
    (e : f =ᶠ[𝓝 0] g) : x = y := by
  have w := (iff_expansion.mp h).eq_formalMultilinearSeries_of_eventually (iff_expansion.mp k) e
  apply PowerSeries.ext
  intro n
  have d := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) w
  simpa only [series,FormalMultilinearSeries.coeff_ofScalars] using d

theorem Expansion.congr (h : Expansion x f) (e : f =ᶠ[𝓝 0] g) : Expansion x g := by
  filter_upwards [h,e] with v hv he
  exact he ▸ hv

theorem Expansion.equal (h : Expansion x f) (k : Expansion x g) : f =ᶠ[𝓝 0] g := by
  filter_upwards [h,k] with v a b
  exact a.unique b

end SU8.Holomorphic
