import SU8.LocalInverse

/-! Use the triangular map (v,u) ↦ (v,F(v,u)) to solve the local equation with a
prescribed simple root. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

abbrev Plane := ℂ × ℂ

private theorem plane_injective (D : Plane →L[ℂ] ℂ) (hd : D (0,1) ≠ 0) :
    Function.Injective ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod D) := by
  intro b c e
  have t := congrArg Prod.fst e
  have t₁ : (b-c).1 = 0 := sub_eq_zero.mpr t
  have t₂ : D (b-c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr (congrArg Prod.snd e)
  have k : b-c = (b-c).2 • ((0,1):Plane) := by
    ext <;> simp [t₁]
  have d : (b-c).2 = 0 := by
    rw [k,map_smul,smul_eq_mul] at t₂
    exact (mul_eq_zero.mp t₂).resolve_right hd
  exact sub_eq_zero.mp (by rw [k,d,zero_smul])

theorem solve {F : Plane → ℂ} {r : ℂ}
    (h : AnalyticAt ℂ F (0,a)) (e : F (0,a) = 0)
    (d : HasDerivAt (fun y => F (0,y)) r a) (hr : r ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = a ∧ (∀ᶠ v in 𝓝 0, F (v,g v) = 0) := by
  let G := fun b : Plane => (b.1,F b)
  have hg : AnalyticAt ℂ G (0,a) := analyticAt_fst.prod h
  have hF := h.hasStrictFDerivAt.hasFDerivAt
  have hv : HasDerivAt (fun y : ℂ => ((0:ℂ),y)) (0,1) a := by
    simpa using (((hasDerivAt_const a (0:ℂ)).hasFDerivAt).prodMk
      (hasDerivAt_id' a).hasFDerivAt).hasDerivAt
  have hd : fderiv ℂ F (0,a) (0,1) = r :=
    (hF.comp_hasDerivAt a hv).unique d
  have hi : Function.Injective (fderiv ℂ G (0,a)) := by
    have u : HasFDerivAt G ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ F (0,a))) (0,a) :=
      hasFDerivAt_fst.prodMk hF
    rw [u.fderiv]
    exact plane_injective _ (hd ▸ hr)
  obtain ⟨J,hJ,h₀,hR,_⟩ := open_inverse hg hi
  have eg : G (0,a) = (0,0) := Prod.ext rfl e
  rw [eg] at hJ h₀ hR
  have hv₀ : AnalyticAt ℂ (fun v : ℂ => (v,(0:ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hiJ := hJ.comp (f := fun v : ℂ => (v,(0:ℂ))) hv₀
  refine ⟨fun v => (J (v,0)).2, analyticAt_snd.comp hiJ,congrArg Prod.snd h₀,?_⟩
  filter_upwards [hv₀.continuousAt.eventually hR] with v hv'
  have e₁ : (J (v,0)).1 = v := congrArg Prod.fst hv'
  have e₂ : F (J (v,0)) = 0 := congrArg Prod.snd hv'
  exact (show (v,(J (v,0)).2) = J (v,0) from Prod.ext e₁.symm rfl).symm ▸ e₂

end SU8.Holomorphic
