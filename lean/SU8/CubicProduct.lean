import SU8.BranchFiber
import SU8.CubicNorm
import Mathlib.LinearAlgebra.Vandermonde

/-! The multiplication table is diagonal in the three distinct evaluation
coordinates. This proves the local resultant product without requiring the second
polynomial to retain its degree. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial Matrix SU8.CubicRing SU8.BranchResultant

def RootLaw (p : V ℂ) (v : ℂ) := v^3 = p 0 + p 1*v + p 2*v^2
variable {p : V ℂ} {v : ℂ}

def evaluation (h : RootLaw p v) : Elem p →+* ℂ where
  toFun x := x.a + v*x.b + v^2*x.c
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp;ring
  map_mul' x y := by
    simp only [mul_a,mul_b,mul_c]
    unfold RootLaw at h
    linear_combination -(x.b*y.c+x.c*y.b+p 2*(x.c*y.c)+v*(x.c*y.c))*h

theorem gen_eval (h : RootLaw p v) : evaluation h (gen p) = v := by
  change (gen p).a+v*(gen p).b+v^2*(gen p).c = v
  simp

theorem eval_polynomial (h : RootLaw p v) (g : P) :
    evaluation h (eval₂RingHom (emb p) (gen p) g) = eval v g := by
  have e : (evaluation h).comp (emb p) = RingHom.id ℂ := by
    ext x
    change (emb p x).a+v*(emb p x).b+v^2*(emb p x).c = x
    simp
  rw [coe_eval₂RingHom,hom_eval₂,gen_eval,e]
  rfl

theorem diagonalize {u : V ℂ} (h : ∀ i, RootLaw p (u i)) (x : Elem p) :
    vandermonde u * table x = diagonal (fun i => evaluation (h i) x) * vandermonde u := by
  ext i j
  rw [mul_apply,diagonal_mul,vandermonde_apply]
  have a := map_mul (evaluation (h i)) x (gen p ^ j.val)
  rw [map_pow,gen_eval] at a
  rw [← a]
  let y := x * gen p ^ j.val
  change (∑ k : Fin 3, u i ^ k.val * vec y k) = y.a + u i * y.b + u i^2*y.c
  simp [Fin.sum_univ_succ,vec,add_assoc]

theorem norm_split {u : V ℂ} (h : ∀ i, RootLaw p (u i))
    (e : Function.Injective u) (x : Elem p) : CubicRing.norm x = ∏ i, evaluation (h i) x := by
  have d := congrArg Matrix.det (diagonalize h x)
  rw [det_mul,det_mul,det_diagonal,mul_comm] at d
  exact mul_right_cancel₀ (det_vandermonde_ne_zero_iff.mpr e) d

theorem root_law {b : P} (h : Law b.coeff p) (hb : b.natDegree ≤ 3)
    (hv : eval v b = 0) : RootLaw p v := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hb)] at hv
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,mul_one,zero_add] at hv
  have e₀ : b.coeff 3*p 0 = -b.coeff 0 := h.rel 0
  have e₁ : b.coeff 3*p 1 = -b.coeff 1 := h.rel 1
  have e₂ : b.coeff 3*p 2 = -b.coeff 2 := h.rel 2
  unfold RootLaw
  apply h.unit.mul_right_cancel
  linear_combination hv - e₀ - v*e₁ - v^2*e₂

theorem product {b g : P} {m : ℕ} {u : V ℂ}
    (hb : b.natDegree ≤ 3) (hl : b.coeff 3 ≠ 0) (hm : Even m) (hg : g.natDegree ≤ m)
    (hu : ∀ i, eval (u i) b = 0) (hi : Function.Injective u) :
    proj 3 m b g = b.coeff 3^m * ∏ i, eval (u i) g := by
  have h := normalized b.coeff _ (mul_inv_cancel₀ hl)
  have d (i) := root_law h hb (hu i)
  rw [proj,polynomial_norm h hm hg,norm_split d hi]
  simp only [eval_polynomial]

end SU8.Holomorphic
