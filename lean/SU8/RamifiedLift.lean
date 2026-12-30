import SU8.RamifiedCoordinate

/-! Lift the selected branch through both inverse laws and transport the
nonvanishing tests. The simple resultant gives the exact ramification index. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.Exceptional
variable {r : Data}

theorem ramified_from (h : r.Good) (hz : eval z r.Q = 0)
    (g : ℂ → ℂ) (L : BranchAt r z t y (fun v => v) g)
    (hq : at0 (curve r.q z t y) = 0) (hd : at0 (curve r.d z t y) ≠ 0)
    (d : deriv (qValue r z g) 0 ≠ 0) : ∃ w x J, Ramification r z w x g J := by
  have ht : at0 t = 0 := PowerSeries.constantCoeff_X
  have hj := (h.off z (by rw [eval_mul,hz,zero_mul])).2.1
  obtain ⟨l,_,hg,hb⟩ := L
  have ha := hg.analytic
  have ge := hg.start.symm
  have kv : Expansion (curve r.q z t y) (qValue r z g) := variable_t.curve hg z r.q
  have e₀ : qValue r z g 0 = 0 := kv.start.symm.trans hq
  obtain ⟨J,hJ,eJ,hR,hL⟩ := univariate kv.analytic d
  rw [e₀] at hJ eJ hR
  obtain ⟨w,hw,hw₀,hf,_⟩ := substituted hJ eJ kv.analytic hR
  let u := fun v : ℂ => J (v^2)
  have eu : u 0 = 0 := hw.start.symm.trans hw₀
  have cg : AnalyticAt ℂ (fun v => g (u v)) 0 :=
    (show AnalyticAt ℂ g (u 0) by rwa [eu]).comp (f := u) hw.analytic
  obtain ⟨x,hx⟩ := expansion cg
  have hx₀ : at0 x = at0 y := by rw [hx.start,eu,ge]
  have hv : ∀ᶠ v in 𝓝 0, value r.b (z+u v) (g (u v)) = 0 :=
    hw.analytic.continuousAt.eventually (show ∀ᶠ v in 𝓝 (u 0), value r.b (z+v) (g v) = 0 by rwa [eu])
  have ex : curve r.b z w x = 0 := (hw.curve hx z r.b).unique zero_expansion hv
  have eq : curve r.q z w x = t^2 := (hw.curve hx z r.q).unique (variable_t.pow 2) hf
  have at₀ (p : B) : at0 (curve p z w x) = at0 (curve p z t y) := by
    rw [BranchFiber.start _ _ hw₀,hx₀,BranchFiber.start _ _ ht]
  have v : r.Lift z w x := ⟨hw₀,ex,(at₀ r.norm).symm ▸ l.length,l.weight⟩
  refine ⟨w,x,J,ha,hb,hJ,eJ,hR,hL,⟨v,hw,hx,hv⟩,eq,?_,(at₀ r.d).symm ▸ hd⟩
  have hs := h.simple.of_mul_left
  have e : value r.q z (at0 y) = 0 := by rw [← BranchFiber.start _ _ ht,hq]
  rw [← exact_order h.cubic h.degreeQ hj hs hs.ne_zero hw₀ hx₀ ex e,eq,PowerSeries.order_X_pow]

theorem ramified (h : r.Good) (hz : eval z r.Q = 0) :
    ∃ w x g J, Ramification r z w x g J := by
  have ht : at0 t = 0 := PowerSeries.constantCoeff_X
  obtain ⟨y,l,hq,hd,ho⟩ := h.liftQ hz ht
  have hj := (h.off z (by rw [eval_mul,hz,zero_mul])).2.1
  obtain ⟨g,hg,ha,ge,hb⟩ := cubic variable_t ht h.cubic hj rfl l.cubic
  have kv : Expansion (curve r.q z t y) (qValue r z g) := variable_t.curve hg z r.q
  rw [PowerSeries.order_X] at ho
  obtain ⟨w,x,J,e⟩ := ramified_from h hz g ⟨l,variable_t,hg,hb⟩ hq hd (kv.first_ne ho)
  exact ⟨w,x,g,J,e⟩

end SU8.Holomorphic
