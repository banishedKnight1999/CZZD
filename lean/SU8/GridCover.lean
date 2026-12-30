import SU8.GridPolynomial

/-! Multiply all roots by the grid denominator, then work only
with integer arguments. This covers real roots with multiplicity
and permits extra grid points. -/
open Polynomial SU8.BitCost
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 900000

def grid (v κ : ℕ) (l : List ℤ) :=
  guesses (v+κ+2) l.length ((poly l).scaleRoots (2^κ))

theorem scale_degree (κ : ℕ) (l : List ℤ) :
    ((poly l).scaleRoots (2^κ)).natDegree ≤ l.length := by
  rw [natDegree_scaleRoots]
  exact poly_degree l

theorem grid_spec {v : ℕ} {l : List ℤ} {r : ℝ} (hp : presents v l r) (κ : ℕ) :
    ∃ x ∈ grid v κ l, |(x:ℝ)/2^κ-r| ≤ 2/2^κ := by
  have hz : eval r (liftZ (poly l)) = 0 := (horner_eq l r).trans hp.2.2
  have h₀ : poly l ≠ 0 := poly_nonzero hp.2.1
  have hs : eval (2^κ*r) (liftZ ((poly l).scaleRoots (2^κ))) = 0 := by
    rw [liftZ,eval_map] at hz ⊢
    simpa only [map_pow,map_ofNat] using
      (scaleRoots_eval₂_eq_zero (Int.castRingHom ℝ) (s:=(2:ℤ)^κ) hz)
  have h : |2^κ*r| < 2^(v+κ+2) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^κ),pow_add,pow_add]
    have e : |r| < (2:ℝ)^v * 2^2 := by linarith [root_size hp,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=v)]
    convert mul_lt_mul_of_pos_left e (show 0 < (2:ℝ)^κ by positivity) using 1
    ring
  obtain ⟨x,hx,he⟩ := (cover _ _ _ (scale_degree κ l)).1
    _ h (scaleRoots_ne_zero h₀ _) hs
  refine ⟨x,hx,?_⟩
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^κ)]
  exact div_le_div_of_nonneg_right he (by positivity)

end SU8.Newton
