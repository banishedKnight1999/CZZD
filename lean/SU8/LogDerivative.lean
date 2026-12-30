import SU8.LocalIndex

/-! At every distinct real root the logarithmic derivative
contributes twice the queried sign, regardless of multiplicity. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical

theorem derivative_order (hp : p ≠ 0) (hx : p.eval x = 0) :
    derivative p ≠ 0 ∧ rootMultiplicity x p = rootMultiplicity x (derivative p)+1 ∧
      atRight (derivative p) x = atRight p x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr hx).ne'
  let u := core p x
  let v := C (↑(n+1:ℕ):ℝ)*u+(X-C x)*derivative u
  have a := (factor p x).symm
  rw [hn] at a
  have b : derivative p = (X-C x)^n*v := by
    rw [a,derivative_mul,derivative_pow,derivative_X_sub_C,Nat.succ_sub_one,pow_succ]
    unfold v u;ring
  have c : v.eval x = (↑(n+1:ℕ):ℝ)*(core p x).eval x := by simp [u,v]
  have d : v.eval x ≠ 0 := by
    rw [c];exact mul_ne_zero (by positivity) (regular hp x)
  obtain ⟨h,e⟩ := local_factor b d
  refine ⟨?_,by rw [h,hn],?_⟩
  · rw [b];apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
    intro g;rw [g,eval_zero] at d;exact d rfl
  · rw [atRight,e,c,times,pos (by positivity : (0:ℝ)<↑(n+1:ℕ)),one_mul];rfl

theorem product_sign (hp : p ≠ 0) (hq : q ≠ 0) (x : ℝ) :
    atRight (p*q) x = atRight p x * atRight q x := by
  have a : p*q = (X-C x)^(rootMultiplicity x p+rootMultiplicity x q) * (core p x * core q x) := by
    rw [pow_add,mul_mul_mul_comm,factor,factor]
  have b : (core p x * core q x).eval x ≠ 0 := by
    rw [eval_mul];exact mul_ne_zero (regular hp x) (regular hq x)
  rw [atRight,(local_factor a b).2,eval_mul,times];rfl

theorem query_root (hp : p ≠ 0) (hx : p.eval x = 0) (q : ℝ[X]) :
    pole p (derivative p*q) x = 2*sgn (q.eval x) := by
  obtain ⟨u,v,w⟩ := derivative_order hp hx
  by_cases a : q = 0
  · simp [a,pole]
  have d := mul_ne_zero u a
  have b := rootMultiplicity_mul (x:=x) d
  by_cases e : q.eval x = 0
  · have f := (rootMultiplicity_pos (x:=x) a).mpr e
    rw [pole,if_neg (by omega),e,zero,mul_zero]
  rw [rootMultiplicity_eq_zero e,add_zero] at b
  rw [pole,if_pos ⟨d,by omega⟩,rise_mul hp d,b,v,product_sign u a,w,(outside e).1,
    ← mul_assoc (atRight p x),show atRight p x * atRight p x = 1 from sign_square (regular hp x),
    show rootMultiplicity x (derivative p)+1+rootMultiplicity x (derivative p) =
      2*rootMultiplicity x (derivative p)+1 by omega,pow_succ,pow_mul]
  norm_num

end SU8.SignTable
