import SU8.LocalSeries

/-! The first derivative controls the next coefficient even when
the polynomial coefficients themselves are power series. -/
open Polynomial SU8.BranchSeries
noncomputable section
namespace SU8.LocalSeries
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {x y : S} {a : ℂ}

theorem residue_eval (f : S[X]) (hx : at0 x = a) :
    at0 (eval x f) = eval a (f.map at0) := by
  rw [eval_map,← eval₂_at_apply,hx]

theorem difference (f : S[X]) (hx : at0 x = a) (hy : at0 y = a) :
    ∃ d : S, eval x f - eval y f = (x-y)*d ∧
      at0 d = eval a (derivative (f.map at0)) := by
  induction f using Polynomial.induction_on with
  | C r => exact ⟨0,by simp⟩
  | add p q h k =>
    obtain ⟨u,hu,eu⟩ := h
    obtain ⟨v,hv,ev⟩ := k
    refine ⟨u+v,?_,?_⟩
    · rw [eval_add,eval_add,mul_add,← hu,← hv];ring
    · rw [map_add,eu,ev,Polynomial.map_add,map_add,eval_add]
  | monomial n r h =>
    obtain ⟨u,hu,eu⟩ := h
    rw [pow_succ,← mul_assoc]
    generalize C r * X^n = p at *
    refine ⟨u*x+eval y p,?_,?_⟩
    · rw [eval_mul_X,eval_mul_X];linear_combination x*hu
    · rw [map_add,map_mul,eu,hx,residue_eval p hy,Polynomial.map_mul,Polynomial.map_X,
        derivative_mul,derivative_X,mul_one,eval_add,eval_mul_X]

def correction (f : S[X]) (a : ℂ) (x : S) := x-c ((eval a (derivative (f.map at0)))⁻¹)*eval x f

theorem contract (f : S[X]) (root : eval a (f.map at0) = 0)
    (simple : eval a (derivative (f.map at0)) ≠ 0) : Contract (correction f a) a := by
  constructor
  · intro x hx
    rw [correction,map_sub,map_mul,hx,residue_eval f hx,root,mul_zero,sub_zero]
  · intro x y hx hy n h
    obtain ⟨d,e,h₀⟩ := difference f hx hy
    let b := c ((eval a (derivative (f.map at0)))⁻¹)
    have hd : t ∣ 1-b*d := by
      rw [PowerSeries.X_dvd_iff,map_sub,map_one,map_mul,h₀]
      unfold b
      rw [PowerSeries.constantCoeff_C,inv_mul_cancel₀ simple,sub_self]
    have eq : correction f a x - correction f a y = (x-y)*(1-b*d) := by
      change x-b*eval x f-(y-b*eval y f) = _
      linear_combination -b*e
    rw [eq,pow_succ]
    exact mul_dvd_mul h hd

theorem implicit_root (f : S[X]) (root : eval a (f.map at0) = 0)
    (simple : eval a (derivative (f.map at0)) ≠ 0) :
    ∃ x : S, at0 x = a ∧ eval x f = 0 := by
  let x := limitSeries (correction f a) a
  refine ⟨x,initial _ _,?_⟩
  have h : correction f a x = x := (contract f root simple).fixed
  rw [correction,sub_eq_self] at h
  exact (mul_eq_zero.mp h).resolve_left (fun he => inv_ne_zero simple (by
    simpa only [PowerSeries.constantCoeff_C,map_zero] using congrArg at0 he))

end SU8.LocalSeries
