import SU8.TaylorRing

/-! Evaluating both polynomial coordinates commutes with taking the convergent
expansion at zero. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber

theorem Expansion.along (h : Expansion w u) (z : ℂ) (p : P) :
    Expansion (BranchSeries.along z w p) (fun v => p.eval (z + u v)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add,eval_add] using hp.add hq
  | monomial n a =>
    have ha := (constant a).mul (((constant z).add h).pow n)
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simpa only [BranchSeries.along,coe_eval₂RingHom,eval₂_C,eval₂_X,eval_mul,
      eval_C,eval_pow,eval_X] using ha

theorem Expansion.curve (h : Expansion w u) (k : Expansion x f) (z : ℂ) (b : B) :
    Expansion (BranchFiber.curve b z w x) (fun v => value b (z + u v) (f v)) := by
  induction b using Polynomial.induction_on' with
  | add b d hb hd =>
    simpa only [BranchFiber.curve,value,face,Polynomial.map_add,eval_add] using hb.add hd
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simpa only [BranchFiber.curve,value,face,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_X,Polynomial.map_pow,eval_mul,eval_C,eval_pow,eval_X,coe_evalRingHom]
        using (h.along z a).mul (k.pow n)

theorem Expansion.divide (h : Expansion (t*x) f) :
    Expansion x (fun v => if v = 0 then at0 x else f v / v) := by
  filter_upwards [h] with v hv
  by_cases e : v = 0
  · subst v
    have h₀ := hasSum_single (f := term x 0) 0
      (fun i hi => by simp [term,zero_pow hi])
    simpa only [term,if_pos rfl,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff] using h₀
  rw [if_neg e]
  have s : HasSum (fun n => term (t*x) v (n+1)) (f v) := by
    rw [hasSum_nat_add_iff]
    simpa [term,t,PowerSeries.coeff_zero_eq_constantCoeff] using hv
  refine (s.div_const v).congr_fun fun n => ?_
  simp only [term,t,PowerSeries.coeff_succ_X_mul,pow_succ]
  field_simp
  ring

end SU8.Holomorphic
