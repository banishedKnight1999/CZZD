import SU8.ScalarExpansion

/-! An inverse for an analytic endomorphism with injective differential. Both
cancellation laws hold on open neighborhoods. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]

theorem open_inverse {G : E → E} {b : E} (h : AnalyticAt ℂ G b)
    (d : Function.Injective (fderiv ℂ G b)) :
    ∃ J : E → E, AnalyticAt ℂ J (G b) ∧ J (G b) = b ∧
      (∀ᶠ v in 𝓝 (G b), G (J v) = v) ∧ (∀ᶠ v in 𝓝 b, J (G v) = v) := by
  let T := fderiv ℂ G b
  have s : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp d
  let A : E ≃L[ℂ] E := (LinearEquiv.ofBijective T.toLinearMap ⟨d,s⟩).toContinuousLinearEquiv
  have a : HasStrictFDerivAt G (A : E →L[ℂ] E) b := h.hasStrictFDerivAt
  let e := a.toPartialHomeomorph G
  have u : b ∈ e.source := a.mem_toPartialHomeomorph_source
  have v : G b ∈ e.target := a.image_mem_toPartialHomeomorph_target
  refine ⟨e.symm,e.analyticAt_symm' (i := A) u h rfl,e.left_inv u,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds v] with x hx
    exact e.right_inv hx
  · filter_upwards [e.open_source.mem_nhds u] with x hx
    exact e.left_inv hx

end

theorem univariate (h : AnalyticAt ℂ f a) (d : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ v in 𝓝 (f a), f (g v) = v) ∧ (∀ᶠ v in 𝓝 a, g (f v) = v) := by
  apply open_inverse h
  intro x y e
  have he (q : ℂ) : fderiv ℂ f a q = q * deriv f a := by
    rw [deriv,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [he,he] at e
  exact mul_right_cancel₀ d e

end SU8.Holomorphic
