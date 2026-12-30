import SU8.TaylorCurve
import SU8.ImplicitAnalytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Simple roots of the fiber polynomial give unique holomorphic germs. Their Taylor
coefficients agree with the formal implicit recursion at every order. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.BranchResultant

theorem eval_analytic {v : Plane → ℂ} {d : Plane} (h : AnalyticAt ℂ v d) (p : P) :
    AnalyticAt ℂ (fun s => p.eval (v s)) d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add] using hp.fun_add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have ha : AnalyticAt ℂ (fun _ : Plane => a) d := analyticAt_const
    simpa only [eval_mul,eval_pow,eval_X,eval_C] using ha.fun_mul (h.fun_pow n)

theorem value_analytic {v : Plane → ℂ} {d : Plane} (h : AnalyticAt ℂ v d) (b : B) :
    AnalyticAt ℂ (fun s => value b (v s) s.2) d := by
  induction b using Polynomial.induction_on' with
  | add b q hb hq =>
    simpa only [value,face,Polynomial.map_add,eval_add] using hb.fun_add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have hs : AnalyticAt ℂ (fun s : Plane => s.2) d := analyticAt_snd
    simpa only [value,face,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
      eval_mul,eval_pow,eval_X,eval_C,coe_evalRingHom] using (eval_analytic h a).fun_mul (hs.fun_pow n)

variable {b : B}

theorem unique_formal (hw : at0 w = 0) (hd : value (derivative b) z a ≠ 0)
    (hx : at0 x = a) (hy : at0 y = a) (ex : curve b z w x = 0) (ey : curve b z w y = 0) :
    x = y := by
  obtain ⟨d,h,e⟩ := LocalSeries.difference (b.map (along z w)) hx hy
  rw [face_map _ _ hw,face,derivative_map] at e
  have hu : d ≠ 0 := by
    intro eq
    exact hd (e.symm.trans (by rw [eq,map_zero]))
  change curve b z w x - curve b z w y = _ at h
  rw [ex,ey,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hu)

theorem simple (hu : Expansion w u) (hw : at0 w = 0) (hd : value (derivative b) z a ≠ 0)
    (hx : at0 x = a) (ex : curve b z w x = 0) :
    ∃ f, Expansion x f ∧ AnalyticAt ℂ f 0 ∧ f 0 = a ∧
      (∀ᶠ v in 𝓝 0, value b (z + u v) (f v) = 0) := by
  let F := fun s : Plane => value b (z + u s.1) s.2
  have h₀ : z + u 0 = z := by rw [← hu.start,hw,add_zero]
  have hF : AnalyticAt ℂ F (0,a) := by
    have ha : AnalyticAt ℂ (fun s : Plane => u s.1) (0,a) :=
      hu.analytic.comp (f := Prod.fst) analyticAt_fst
    exact value_analytic (analyticAt_const.fun_add ha) b
  have h : F (0,a) = 0 := by
    change value b (z + u 0) a = 0
    rw [h₀,← hx,← BranchFiber.start b z hw,ex,map_zero]
  have d : HasDerivAt (fun y => F (0,y)) (value (derivative b) z a) a := by
    simpa only [F,h₀,value,face,derivative_map] using (face b z).hasDerivAt a
  obtain ⟨f,hf,ef,hv⟩ := solve hF h d hd
  obtain ⟨y,hy⟩ := expansion hf
  have eq : curve b z w y = 0 := (hu.curve hy z b).unique zero_expansion hv
  rw [unique_formal hw hd hx (hy.start.trans ef) ex eq]
  exact ⟨f,hy,hf,ef,hv⟩

theorem cubic (hu : Expansion w u) (hw : at0 w = 0) (hb : b.natDegree ≤ 3)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0) (hx : at0 x = a) (ex : curve b z w x = 0) :
    ∃ f, Expansion x f ∧ AnalyticAt ℂ f 0 ∧ f 0 = a ∧
      (∀ᶠ v in 𝓝 0, value b (z + u v) (f v) = 0) := by
  have hd : (derivative b).natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hb 1)
  have ha : value b z a = 0 := by rw [← hx,← BranchFiber.start b z hw,ex,map_zero]
  exact simple hu hw (avoid hb hd hj ha) hx ex

end SU8.Holomorphic
