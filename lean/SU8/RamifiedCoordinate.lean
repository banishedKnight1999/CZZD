import SU8.AnalyticSquare
import SU8.ExceptionalFiber

/-! At a simple zero of the projected q, invert q on its selected branch. In the
coordinate ρ, the z-increment is J(ρ²) and has order exactly two. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.Exceptional

theorem inverse_at_zero (h : Expansion x f) (h₀ : at0 x = 0)
    (ho : PowerSeries.order x = 1) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, f (J v) = v) ∧ (∀ᶠ v in 𝓝 0, J (f v) = v) := by
  have e : f 0 = 0 := h.start.symm.trans h₀
  simpa only [e] using univariate h.analytic (h.first_ne ho)

theorem substituted {J : ℂ → ℂ} (hJ : AnalyticAt ℂ J 0) (eJ : J 0 = 0)
    (h : AnalyticAt ℂ f 0) (d : ∀ᶠ v in 𝓝 0, f (J v) = v) :
    ∃ w, Expansion w (fun v => J (v^2)) ∧ at0 w = 0 ∧
      (∀ᶠ v in 𝓝 0, f (J (v^2)) = v^2) ∧ AnalyticAt ℂ (fun v => f (J (v^2))) 0 := by
  have hs : AnalyticAt ℂ (fun v : ℂ => v^2) 0 := (variable_t.pow 2).analytic
  have h₀ : (0:ℂ)^2 = 0 := by norm_num
  have hu : AnalyticAt ℂ (fun v => J (v^2)) 0 :=
    (show AnalyticAt ℂ J ((0:ℂ)^2) by rwa [h₀]).comp (f := fun v : ℂ => v^2) hs
  obtain ⟨w,hw⟩ := expansion hu
  have ev : (∀ᶠ v in 𝓝 ((0:ℂ)^2), f (J v) = v) := by rwa [h₀]
  refine ⟨w,hw,by rw [hw.start,h₀,eJ],hs.continuousAt.eventually ev,?_⟩
  have hf : AnalyticAt ℂ f (J ((0:ℂ)^2)) := by rwa [h₀,eJ]
  exact hf.comp (f := fun v => J (v^2)) hu

def BranchAt (r : Data) (z : ℂ) (w x : S) (u f : ℂ → ℂ) : Prop :=
  r.Lift z w x ∧ Expansion w u ∧ Expansion x f ∧
  (∀ᶠ v in 𝓝 0, value r.b (z + u v) (f v) = 0)

def qValue (r : Data) (z : ℂ) (g : ℂ → ℂ) (v : ℂ) := value r.q (z+v) (g v)

structure Ramification (r : Data) (z : ℂ) (w x : S) (g J : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g 0
  cubic : ∀ᶠ v in 𝓝 0, value r.b (z+v) (g v) = 0
  inverse : AnalyticAt ℂ J 0
  zero : J 0 = 0
  right : ∀ᶠ v in 𝓝 0, qValue r z g (J v) = v
  left : ∀ᶠ v in 𝓝 0, J (qValue r z g v) = v
  lifted : BranchAt r z w x (fun v => J (v^2)) (fun v => g (J (v^2)))
  radical : curve r.q z w x = t^2
  order : PowerSeries.order w = ↑(2:ℕ)
  distinct : at0 (curve r.d z w x) ≠ 0

end SU8.Holomorphic
