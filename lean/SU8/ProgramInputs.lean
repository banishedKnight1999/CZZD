import SU8.PolynomialProgram

/-! Prove the root-scan preconditions using the actual interpolation,
rather than assuming coefficient sizes, the degree or individual tests. -/
open SU8.Compiler SU8.BitCost SU8.RootFamily SU8.GridInterpolant SU8.ReducedTransfer
open SU8.Algorithm SU8.IntegralTransfer Polynomial
noncomputable section
namespace SU8.PolynomialProgram
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {s : Source}

theorem degree (h : Agrees s) (m : s.branches) : (equation s).natDegree = 294 := by
  obtain ⟨c,hc,e⟩ := equation_spec h m
  rw [← natDegree_map_eq_of_injective (p:=equation s) (IsFractionRing.injective ℤ ℚ),
    e,natDegree_C_mul hc,exact_degree (h.factors (h.orders m))]

theorem integer_real (p : ℤ[X]) : p.map (Int.castRingHom ℝ) = (p.map rat).map inc := by
  rw [map_map]
  congr 1

theorem root_iff (h : Agrees s) (m : s.branches) (z : ℝ) :
    value (equation s) z = 0 ↔ z ∈ queue s := by
  obtain ⟨c,hc,e⟩ := equation_spec h m
  rw [in_queue h m,value,← eval_map,integer_real,e,Polynomial.map_mul,Polynomial.map_C,
    eval_mul,eval_C,mul_eq_zero,or_iff_right ((map_ne_zero_iff inc (by exact inc.injective)).mpr hc)]
  rw [Source.real,real_reduced]

variable {ι : Type} {b : Program ι} {x : ι → ℤ} {v : ℕ}

theorem inputs (h : Agrees s) (m : s.branches) (w : At b s x) (hv : 1 ≤ v)
    (hx : ∀ i, |x i| ≤ 2^v) :
    RootScan.Inputs (data b x) s ((P b).map (MvPolynomial.eval x))
      ((F b).map (MvPolynomial.eval x)) (k b) (H b*v) := by
  obtain ⟨a,e⟩ := paired b w
  refine ⟨a ▸ ?_,?_,Nat.lt_succ_of_le natDegree_map_le,?_,bounds b hv hx⟩
  · exact degree h m
  · intro y hy;rw [a];exact (root_iff h m y).mpr hy
  · intro y;rw [e]

end SU8.PolynomialProgram
