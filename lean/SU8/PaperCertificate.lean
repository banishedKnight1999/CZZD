import SU8.ResidueData
import SU8.Algorithm

/-!
# Appendix C.2. Specialize the projection to the checked residue lists.

The witnesses in ResidueData certify concrete polynomial identities over
the field with 1009 elements. Here those identities feed the quotient
used by Algorithm. The last theorems specify exactly which reduction
hypotheses are needed to transfer the checks to characteristic zero.
-/
noncomputable section
namespace SU8.PaperCertificate

open Polynomial SU8.Residue SU8.Residue.Code SU8.ResidueData
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def anchor : Algorithm.Data K :=
  ⟨(L Pi0).value, (L AA).value, (L Q).value, (L E).value⟩

theorem checked_factors : Algorithm.Factors anchor := by
  refine ⟨Pi0_profile.1, AA_profile.1, Q_profile.1, E_profile.1, ?_, ?_⟩
  · refine ⟨(L Raw).value, ?_⟩
    have h := division_one
    simp only [Code.eval_mul, Code.eval_pow] at h
    exact h.symm
  · exact ⟨(L S).value, factorization_D9⟩

theorem checked_quotient : Algorithm.reduced anchor = (L S).value := by
  apply mul_left_cancel₀ (Algorithm.denominator_nonzero checked_factors)
  rw [mul_comm _ (Algorithm.reduced anchor), Algorithm.exact_division checked_factors]
  exact factorization_D9

theorem checked_projection :
    (Algorithm.intermediate anchor).natDegree = 342 ∧
    (Algorithm.reduced anchor).natDegree = 294 ∧
    (Algorithm.reduced anchor).leadingCoeff = (450 : K) ∧
    Squarefree (Algorithm.reduced anchor) ∧
    IsCoprime (Algorithm.reduced anchor)
      (derivative (Algorithm.reduced anchor) * excludedS) := by
  refine ⟨Algorithm.intermediate_degree checked_factors, Algorithm.exact_degree checked_factors, ?_⟩
  rw [checked_quotient]
  refine ⟨?_, sqfree_S, ?_⟩
  · simpa only [Nat.cast_ofNat] using S_profile.2
  · simpa only [excludedS, mul_assoc] using D15

/-- Evaluate the product Q E on all of the manuscript's interpolation nodes. -/
theorem grid_check : ∀ i : Fin 295, run i.val R % 1009 ≠ 0 := by
  decide +kernel

theorem grid_nonzero {i : ℕ} (hi : i ≤ 294) :
    eval (i : K) (L R).value ≠ 0 := by
  change eval ((Nat.castRingHom K) i) ((series R).map (Nat.castRingHom K)) ≠ 0
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, run_eval]
  change (↑(run i R) : K) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff K 1009, Nat.dvd_iff_mod_eq_zero]
  exact grid_check ⟨i, Nat.lt_succ_of_le hi⟩

theorem grid_denominator {i : ℕ} (hi : i ≤ 294) :
    eval (i : K) (Algorithm.denominator anchor) ≠ 0 := by
  have h := grid_nonzero hi
  rw [← product_R, Code.eval_mul, Polynomial.eval_mul] at h
  simp only [Algorithm.denominator, anchor, Polynomial.eval_mul, Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero 8 (left_ne_zero_of_mul h))
    (pow_ne_zero 2 (right_ne_zero_of_mul h))

/-- An integer representative of Q E with this nonzero reduction cannot
vanish at any of the 295 integer sample points. -/
theorem lift_grid (p : ℤ[X]) {u : K} (hu : u ≠ 0)
    (hp : p.map (Int.castRingHom K) = C u * (L R).value)
    {i : ℕ} (hi : i ≤ 294) : eval (i : ℤ) p ≠ 0 := by
  intro hz
  have h := congrArg (eval ((Int.castRingHom K) (i : ℤ))) hp
  rw [Polynomial.eval_map, eval₂_at_apply, hz, map_zero, Polynomial.eval_mul, eval_C,
      map_natCast] at h
  exact mul_ne_zero hu (grid_nonzero hi) h.symm

/-- After clearing denominators, a nonvanishing leading coefficient
preserves the degree. Count distinct real roots, including nonsimple ones. -/
theorem real_root_bound (p : ℤ[X]) (hp : (p.leadingCoeff : K) ≠ 0)
    {u : K} (hu : u ≠ 0)
    (he : p.map (Int.castRingHom K) = C u * Algorithm.reduced anchor) :
    p.natDegree = 294 ∧ (p.map (Int.castRingHom ℝ)).roots.toFinset.card ≤ 294 := by
  have hd := natDegree_map_of_leadingCoeff_ne_zero (p := p) (Int.castRingHom K) hp
  rw [he, natDegree_mul (C_ne_zero.mpr hu) (Algorithm.reduced_nonzero checked_factors),
    natDegree_C, zero_add, Algorithm.exact_degree checked_factors] at hd
  refine ⟨hd.symm, ?_⟩
  rw [hd]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

/-- Apply the checked coprimality witnesses to a rational polynomial and
its excluded locus, both given by integer representatives. -/
theorem simple_and_regular {F : Type*} [Field F] [Algebra ℚ F] (p q : ℤ[X]) (hp : (p.leadingCoeff : K) ≠ 0)
    (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ep : p.map (Int.castRingHom K) = C u * Algorithm.reduced anchor)
    (eq : q.map (Int.castRingHom K) = C v * excludedS)
    {x : F} (hx : aeval x (p.map (algebraMap ℤ ℚ)) = 0) :
    aeval x (derivative (p.map (algebraMap ℤ ℚ))) ≠ 0 ∧
    aeval x (q.map (algebraMap ℤ ℚ)) ≠ 0 := by
  rw [checked_quotient] at ep
  exact rational_simple_avoid (lift_D15 p q hp u v hu hv ep eq) hx

end SU8.PaperCertificate
