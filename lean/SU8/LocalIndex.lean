import SU8.LocalSigns

/-! Twice the signed contribution of a real pole of q/p.
Adding any polynomial to the quotient preserves this contribution. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
def pole (p q : ℝ[X]) (x : ℝ) :=
  if q ≠ 0 ∧ rootMultiplicity x q < rootMultiplicity x p then rise (p*q) x else 0

theorem vanish (h : p.eval x ≠ 0) (q : ℝ[X]) : pole p q x = 0 := by
  simp [pole,rootMultiplicity_eq_zero h]

theorem rise_mul (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    rise (p*q) x = (1-(-1:ℝ)^(rootMultiplicity x p+rootMultiplicity x q)) *
      (atRight p x * atRight q x) := by
  have a : p*q = (X-C x)^(rootMultiplicity x p+rootMultiplicity x q) * (core p x * core q x) := by
    rw [pow_add,mul_mul_mul_comm, factor,factor]
  have b : (core p x * core q x).eval x ≠ 0 := by
    rw [eval_mul];exact mul_ne_zero (regular hp x) (regular hq x)
  obtain ⟨d,e⟩ := local_factor a b
  rw [rise,atLeft,atRight,d,e,eval_mul,times,sub_mul,one_mul];rfl

theorem flip (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    pole p q x + pole q p x = rise (p*q) x := by
  unfold pole
  rcases lt_trichotomy (rootMultiplicity x q) (rootMultiplicity x p) with a|a|a
  · simp [a,not_lt.mpr a.le,hq]
  · simp [a,rise_mul hp hq,← two_mul,pow_mul]
  · simp [a,not_lt.mpr a.le,hp,mul_comm q p]

theorem nearer (hq : q ≠ 0) (h : rootMultiplicity x q < rootMultiplicity x p) (r : ℝ[X]) :
    q+p*r ≠ 0 ∧ rootMultiplicity x (q+p*r) = rootMultiplicity x q ∧
      atRight (q+p*r) x = atRight q x := by
  let n := rootMultiplicity x p-rootMultiplicity x q
  let u := core q x+(X-C x)^n*core p x*r
  have a : q+p*r = (X-C x)^rootMultiplicity x q*u := by
    unfold u
    rw [mul_add,factor,← mul_assoc,← mul_assoc,← pow_add,
      show rootMultiplicity x q + n = rootMultiplicity x p by unfold n;omega,factor]
  have e : u.eval x = (core q x).eval x := by
    have d : n ≠ 0 := by unfold n;omega
    simp [u,zero_pow d]
  have b : u.eval x ≠ 0 := e.symm ▸ regular hq x
  obtain ⟨d,g⟩ := local_factor a b
  refine ⟨?_,d,?_⟩
  · rw [a];apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
    intro k;rw [k,eval_zero] at b;exact b rfl
  · rw [atRight,g,e];rfl

theorem add_poly (hp : p ≠ 0) (q r : ℝ[X]) (x : ℝ) :
    pole p (q+p*r) x = pole p q x := by
  by_cases a : q ≠ 0 ∧ rootMultiplicity x q < rootMultiplicity x p
  · obtain ⟨b,d,e⟩ := nearer a.1 a.2 r
    rw [pole,pole,if_pos a,if_pos ⟨b,d.trans_lt a.2⟩,rise_mul hp b,rise_mul hp a.1,d,e]
  have b : ¬ (q+p*r ≠ 0 ∧ rootMultiplicity x (q+p*r) < rootMultiplicity x p) := by
    rintro ⟨d,e⟩
    obtain ⟨u,v,_⟩ := nearer d e (-r)
    rw [show q+p*r+p*(-r)=q by ring] at u v
    exact a ⟨u,v.trans_lt e⟩
  simp only [pole,if_neg a,if_neg b]

end SU8.SignTable
