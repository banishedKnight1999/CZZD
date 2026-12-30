import SU8.LocalSquare

/-! The local parameter divides every change along a simple
branch. For a simple projected zero the vanishing order is
therefore exactly the order of the parameter. -/
open Polynomial SU8.BranchSeries SU8.BranchResultant SU8.LocalSeries
noncomputable section
namespace SU8.BranchFiber
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

variable {b g : B} {z a : ℂ} {w x : S} {m : ℕ}

theorem eval_const {T : Type} [CommRing T] (φ : P →+* T) (p : B) (a : ℂ) :
    eval (φ (C a)) (p.map φ) = φ (eval (C a) p) := by
  rw [eval_map,eval₂_at_apply]

theorem constant_dvd (p : B) (z a : ℂ) (w : S) :
    w ∣ curve p z w (c a) - c (value p z a) := by
  have e : along z w (C a) = c a := eval₂_C _ _
  have k : evalRingHom z (C a) = a := eval_C
  have h₁ : curve p z w (c a) = along z w (eval (C a) p) := by
    rw [curve,← e,eval_const]
  have h₂ : value p z a = eval z (eval (C a) p) := by
    have h := eval_const (evalRingHom z) p a
    rw [k] at h
    exact h
  have d := sub_dvd_eval_sub (c z + w) (c z) ((eval (C a) p).map c)
  rw [add_sub_cancel_left,eval_map,eval_map,eval₂_at_apply] at d
  rw [h₁,h₂]
  exact d

theorem root_dvd (hb : b.natDegree ≤ 3) (hj : eval z (proj 3 2 b (derivative b)) ≠ 0)
    (hw : at0 w = 0) (hx : at0 x = a) (h : curve b z w x = 0) : w ∣ x-c a := by
  have ha : value b z a = 0 := by rw [← hx,← start b z hw,h,map_zero]
  have hd : (derivative b).natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hb 1)
  obtain ⟨u,e,hu⟩ := LocalSeries.difference (b.map (along z w)) hx
    (show at0 (c a) = a from PowerSeries.constantCoeff_C _)
  rw [face_map _ _ hw,face,derivative_map] at hu
  have ne : IsUnit u := LocalSeries.unit (hu.symm ▸ avoid hb hd hj ha)
  have d := constant_dvd b z a w
  rw [ha,map_zero,sub_zero] at d
  change curve b z w x - curve b z w (c a) = _ at e
  rw [h,zero_sub] at e
  exact ne.dvd_mul_right.mp (e ▸ dvd_neg.mpr d : w ∣ (x-c a)*u)

theorem along_dvd (hb : b.natDegree ≤ 3) (hj : eval z (proj 3 2 b (derivative b)) ≠ 0)
    (hw : at0 w = 0) (hx : at0 x = a) (h : curve b z w x = 0)
    (hg : value g z a = 0) : w ∣ curve g z w x := by
  have d := constant_dvd g z a w
  rw [hg,map_zero,sub_zero] at d
  have e : w ∣ curve g z w x - curve g z w (c a) :=
    (root_dvd hb hj hw hx h).trans (sub_dvd_eval_sub x (c a) _)
  simpa only [sub_add_cancel] using dvd_add e d

theorem order_le_of_dvd {x y : S} (d : x ∣ y) : PowerSeries.order x ≤ PowerSeries.order y := by
  obtain ⟨w,rfl⟩ := d
  rw [PowerSeries.order_mul]
  exact le_self_add

theorem exact_order (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ m)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0)
    (hs : (proj 3 m b g).Separable) (hn : proj 3 m b g ≠ 0)
    (hw : at0 w = 0) (hx : at0 x = a) (h : curve b z w x = 0)
    (hv : value g z a = 0) : PowerSeries.order (curve g z w x) = PowerSeries.order w := by
  refine le_antisymm ((order_le_of_dvd (contribution hb hg h)).trans ?_)
    (order_le_of_dvd (along_dvd hb hj hw hx h hv))
  have hm : ((proj 3 m b g).rootMultiplicity z : ℕ∞) ≤ 1 := by
    exact_mod_cast rootMultiplicity_le_one_of_separable hs z
  rw [along_order hn z hw]
  exact (mul_le_mul_right' hm _).trans (by rw [one_mul])

end SU8.BranchFiber
