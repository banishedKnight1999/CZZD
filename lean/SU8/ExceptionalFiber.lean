import SU8.BranchOrder
import SU8.SeriesBranches

/-! Exceptional fibers. A single formal lift of the common root
suffices for the lower bounds on the multiplicities. -/
open Polynomial SU8.BranchSeries SU8.BranchResultant SU8.BranchFiber
noncomputable section
namespace SU8.Exceptional
set_option maxRecDepth 9000
set_option maxHeartbeats 850000

structure Data where
  b : B
  q : B
  d : B
  norm : B
  p₀ : B
  p₁ : B

namespace Data
variable (r : Data)
def marker := r.p₀^2-r.q*r.p₁^2
def Z := proj 3 72 r.b r.marker
def Q := proj 3 4 r.b r.q
def E := proj 3 4 r.b r.d
def J := proj 3 2 r.b (derivative r.b)
def N := proj 3 2 r.b r.norm

structure Good : Prop where
  cubic : r.b.natDegree ≤ 3
  degreeQ : r.q.natDegree ≤ 4
  degreeD : r.d.natDegree ≤ 4
  degreeN : r.norm.natDegree ≤ 2
  degreeZ : r.marker.natDegree ≤ 72
  simple : (r.Q*r.E).Separable
  off : ∀ z, eval z (r.Q*r.E) = 0 →
    eval z (r.b.coeff 3) ≠ 0 ∧ eval z r.J ≠ 0 ∧ eval z r.N ≠ 0 ∧ z^2+4 ≠ 0

structure Lift (z : ℂ) (w x : S) : Prop where
  centre : at0 w = 0
  cubic : curve r.b z w x = 0
  length : at0 (curve r.norm z w x) ≠ 0
  weight : z^2+4 ≠ 0

variable {r} {z : ℂ} {w x : S}

theorem Good.liftE (h : r.Good) (hz : eval z r.E = 0) (hw : at0 w = 0) :
    ∃ x, r.Lift z w x ∧ at0 (curve r.d z w x) = 0 ∧ at0 (curve r.q z w x) ≠ 0 := by
  obtain ⟨hl,hj,hn,hwz⟩ := h.off z (by rw [eval_mul,hz,mul_zero])
  obtain ⟨a,ha,he⟩ := choose_root h.cubic h.degreeD hl hz
  obtain ⟨x,hx,hc⟩ := branch h.cubic hj ha hw
  have hq : eval z r.Q ≠ 0 := by
    intro u
    obtain ⟨f,g,e⟩ := h.simple.isCoprime
    have m := congrArg (evalRingHom z) e
    simp only [coe_evalRingHom,eval_add,eval_mul,u,hz,mul_zero,zero_add,eval_one] at m
    exact zero_ne_one m
  refine ⟨x,⟨hw,hc,?_,hwz⟩,?_,?_⟩
  · rw [start _ _ hw,hx];exact avoid h.cubic h.degreeN hn ha
  · rw [start _ _ hw,hx];exact he
  · rw [start _ _ hw,hx];exact avoid h.cubic h.degreeQ hq ha

theorem Good.liftQ (h : r.Good) (hz : eval z r.Q = 0) (hw : at0 w = 0) :
    ∃ x, r.Lift z w x ∧ at0 (curve r.q z w x) = 0 ∧ at0 (curve r.d z w x) ≠ 0 ∧
      PowerSeries.order (curve r.q z w x) = PowerSeries.order w := by
  obtain ⟨hl,hj,hn,hwz⟩ := h.off z (by rw [eval_mul,hz,zero_mul])
  obtain ⟨a,ha,hq⟩ := choose_root h.cubic h.degreeQ hl hz
  obtain ⟨x,hx,hc⟩ := branch h.cubic hj ha hw
  have he : eval z r.E ≠ 0 := by
    intro u
    obtain ⟨f,g,e⟩ := h.simple.isCoprime
    have m := congrArg (evalRingHom z) e
    simp only [coe_evalRingHom,eval_add,eval_mul,u,hz,mul_zero,zero_add,eval_one] at m
    exact zero_ne_one m
  refine ⟨x,⟨hw,hc,?_,hwz⟩,?_,?_,?_⟩
  · rw [start _ _ hw,hx];exact avoid h.cubic h.degreeN hn ha
  · rw [start _ _ hw,hx];exact hq
  · rw [start _ _ hw,hx];exact avoid h.cubic h.degreeD he ha
  · have hs := h.simple.of_mul_left
    exact exact_order h.cubic h.degreeQ hj hs hs.ne_zero hw hx hc hq

def factor (r : Data) (z : ℂ) (w x ρ : S) :=
  curve r.p₀ z w x + ρ * curve r.p₁ z w x

theorem Good.paired (h : r.Good) (v : r.Lift z w x) {ρ : S} (hρ : ρ^2 = curve r.q z w x) :
    r.factor z w x ρ * r.factor z w x (-ρ) ∣ along z w r.Z := by
  have f : r.factor z w x ρ * r.factor z w x (-ρ) = curve r.marker z w x := by
    simp only [factor,curve,marker,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      eval_sub,eval_pow,eval_mul]
    unfold curve at hρ
    rw [← hρ]
    ring
  rw [f]
  exact contribution h.cubic h.degreeZ v.cubic

end Data
end SU8.Exceptional
