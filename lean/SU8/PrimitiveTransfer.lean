import SU8.PrimitivePart

/-! Removing a nonzero scalar preserves the degree, isolated roots, separation bound
and all refinement streams. -/
open Polynomial
noncomputable section
namespace SU8.Interpolant
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {p : ℤ[X]} {n v : ℕ}
open SU8.IsolationDisk SU8.RootIsolation

def factor (p : ℤ[X]) := if p.leadingCoeff < 0 then -p.content else p.content

theorem factor_ne (hp : p ≠ 0) : factor p ≠ 0 := by
  have e : p.content ≠ 0 := mt content_eq_zero_iff.mp hp
  unfold factor
  split <;> simp [e]

theorem factor_eq (p : ℤ[X]) : p = C (factor p) * oriented p := by
  rw [factor,oriented]
  split
  · rw [map_neg,neg_mul_neg];exact p.eq_C_content_mul_primPart
  exact p.eq_C_content_mul_primPart

theorem roots_eq (hp : p ≠ 0) (z : ℂ) :
    zeroAt p z ↔ zeroAt (oriented p) z := by
  have e : (Int.castRingHom ℂ) (factor p) ≠ 0 := by
    change (factor p:ℂ) ≠ 0
    exact_mod_cast factor_ne hp
  unfold zeroAt
  conv_lhs => rw [factor_eq p,eval₂_mul,eval₂_C]
  rw [mul_eq_zero,or_iff_right e]

theorem normalized_data (d : Data n v p) : Data n v (oriented p) :=
  ⟨(oriented_degree p).trans d.degree,leadingCoeff_ne_zero.mp (ne_of_gt (oriented_positive d.nonzero)),
    d.positive,fun i => (coeff_bound d.nonzero i).trans (d.small i)⟩

theorem complete_transfer {l : List Disk} {u : Disk → ℂ}
    (hp : p ≠ 0) (h : Complete (oriented p) l u) : Complete p l u := by
  refine ⟨fun a ha => ?_,fun z hz => h.covers z ((roots_eq hp z).mp hz),h.unique⟩
  have e := h.valid a ha
  refine ⟨(roots_eq hp _).mpr e.root,e.inside,fun w hw g => ?_,e.refine⟩
  have r := e.separated w ((roots_eq hp w).mp hw) g
  rw [oriented_degree] at r
  exact r

end SU8.Interpolant
