import SU8.PaperTests

/-! The product R_* has simple zeros. A real branch that keeps
one sign in a neighbourhood cannot supply such a zero. -/
open Polynomial Filter Topology SU8.Algorithm SU8.ReducedTransfer SU8.Compiler
noncomputable section
namespace SU8.PaperTests
set_option maxHeartbeats 800000

def OneSign (r : ℝ[X]) := ∀ z, eval z r = 0 →
  (∀ᶠ x in 𝓝 z, 0 ≤ eval x r) ∨ (∀ᶠ x in 𝓝 z, eval x r ≤ 0)

theorem crosses {r : ℝ[X]} (h : r.Separable) {z : ℝ} (e : eval z r = 0) :
    (∃ᶠ x in 𝓝 z, eval x r < 0) ∧ (∃ᶠ x in 𝓝 z, 0 < eval x r) := by
  have d := no_common_zero (show IsCoprime r (derivative r) from h) e
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show r.IsRoot z from e)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_mul,eval_add,
    eval_sub,eval_X,eval_C,eval_one,eval_zero,sub_self,zero_mul,one_mul,add_zero,sub_zero] at d
  have left {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 z, P x) : ∃ x, P x ∧ x < z :=
    ((hp.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ x in 𝓝[<] z, x < z from self_mem_nhdsWithin)).exists
  have right {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 z, P x) : ∃ x, P x ∧ z < x :=
    ((hp.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ x in 𝓝[>] z, z < x from self_mem_nhdsWithin)).exists
  rcases lt_or_gt_of_ne d with hn|hp
  · have a : ∀ᶠ x in 𝓝 z, eval x q < 0 := q.continuous.continuousAt.eventually (gt_mem_nhds hn)
    constructor
    · intro b
      obtain ⟨x,⟨t,u⟩,v⟩ := right (a.and b)
      exact u (by simp only [eval_mul,eval_sub,eval_X,eval_C];exact mul_neg_of_pos_of_neg (sub_pos.mpr v) t)
    · intro b
      obtain ⟨x,⟨t,u⟩,v⟩ := left (a.and b)
      exact u (by simp only [eval_mul,eval_sub,eval_X,eval_C];exact mul_pos_of_neg_of_neg (sub_neg.mpr v) t)
  · have a : ∀ᶠ x in 𝓝 z, 0 < eval x q := q.continuous.continuousAt.eventually (lt_mem_nhds hp)
    constructor
    · intro b
      obtain ⟨x,⟨t,u⟩,v⟩ := left (a.and b)
      exact u (by simp only [eval_mul,eval_sub,eval_X,eval_C];exact mul_neg_of_neg_of_pos (sub_neg.mpr v) t)
    · intro b
      obtain ⟨x,⟨t,u⟩,v⟩ := right (a.and b)
      exact u (by simp only [eval_mul,eval_sub,eval_X,eval_C];exact mul_pos (sub_pos.mpr v) t)

theorem avoids {s : Source} (h : Agrees s) (o : OneSign (s.real.Q * s.real.E)) (z : ℝ) :
    eval z (denominator s.real) ≠ 0 := by
  have sep : (s.real.Q * s.real.E).Separable := by
    have t := h.simple.map (f:=inc)
    rw [Polynomial.map_mul] at t
    exact t
  have t : eval z (s.real.Q*s.real.E) ≠ 0 := by
    intro e
    obtain ⟨n,p⟩ := crosses sep e
    rcases o z e with hn|hp
    · exact n (hn.mono (fun _ hx => not_lt.mpr hx))
    · exact p (hp.mono (fun _ hx => not_lt.mpr hx))
  rw [eval_mul] at t
  rw [denominator,eval_mul,eval_pow,eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul t)) (pow_ne_zero _ (right_ne_zero_of_mul t))

end SU8.PaperTests
