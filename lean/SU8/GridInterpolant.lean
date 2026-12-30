import SU8.RootScan

/-! Integer implementation of the 295-point interpolation. Use the
product of the denominators before cancellation as a common scale. -/
open Polynomial Finset SU8.IntegralTransfer SU8.Algorithm SU8.ReducedTransfer
noncomputable section
namespace SU8.GridInterpolant
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R]

def base (s : Finset ℕ) (i : ℕ) : R[X] := ∏ j ∈ s.erase i, (X-C (j:R))

def delta (s : Finset ℕ) (i : ℕ) : R := ∏ j ∈ s.erase i, ((i:R)-j)

def divisor (s : Finset ℕ) (d : ℕ → R) (i : ℕ) := d i * delta s i

def scale (s : Finset ℕ) (d : ℕ → R) := ∏ i ∈ s, divisor s d i

def polynomial (s : Finset ℕ) (n d : ℕ → R) :=
  ∑ i ∈ s, C (n i * ∏ j ∈ s.erase i, divisor s d j) * base s i

theorem map_polynomial {S : Type} [CommRing S] (φ : R →+* S) (s : Finset ℕ) (n d : ℕ → R) :
    (polynomial s n d).map φ = polynomial s (φ ∘ n) (φ ∘ d) := by
  have hc (i : ℕ) : Polynomial.map φ (i : R[X]) = (i:S[X]) :=
    map_natCast (Polynomial.mapRingHom φ) i
  simp only [hc,polynomial,base,divisor,delta,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_prod,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,map_mul,
    map_prod,map_sub,map_natCast,Function.comp_apply]

theorem delta_ne (s : Finset ℕ) (i : ℕ) : (delta s i : ℚ) ≠ 0 := by
  refine prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr ?_)
  exact_mod_cast (ne_of_mem_erase hj).symm

theorem basis (s : Finset ℕ) (i : ℕ) :
    Lagrange.basis s (fun j : ℕ => (j:ℚ)) i = C (delta s i : ℚ)⁻¹ * base s i := by
  rw [Lagrange.basis,delta,base,← prod_inv_distrib,map_prod,← prod_mul_distrib]
  rfl

theorem formula (s : Finset ℕ) (n d : ℕ → ℚ) (hd : ∀ i ∈ s, d i ≠ 0) :
    scale s d ≠ 0 ∧ polynomial s n d = C (scale s d) *
      Lagrange.interpolate s (fun i : ℕ => (i:ℚ)) (fun i => n i / d i) := by
  constructor
  · exact prod_ne_zero_iff.mpr (fun i hi => mul_ne_zero (hd _ hi) (delta_ne _ _))
  · change _ = C (scale s d) * ∑ i ∈ s, C (n i / d i) * Lagrange.basis s (fun j : ℕ => (j:ℚ)) i
    rw [polynomial,mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    rw [basis,← mul_assoc,← mul_assoc,← Polynomial.C_mul,← Polynomial.C_mul]
    congr 2
    rw [scale,← prod_erase_mul _ (divisor s d) hi]
    have x := hd i hi
    have y := delta_ne s i
    unfold divisor
    field_simp
    ring

def N (s : Source) (i : ℕ) := eval (i:ℤ) s.num
def D (s : Source) (i : ℕ) := eval (i:ℤ) s.den
def equation (s : Source) := polynomial (range 295) (N s) (D s)

theorem sample (s : Source) (i : ℕ) :
    rat (N s i) = eval (i:ℚ) s.data.P * eval (i:ℚ) s.data.A ∧
    rat (D s i) = eval (i:ℚ) (denominator s.data) := by
  have e (p : ℤ[X]) : rat (eval (i:ℤ) p) = eval (i:ℚ) (p.map rat) := by
    rw [← eval₂_at_apply,← eval_map,map_natCast]
  rw [N,D,e,e]
  simp only [Source.num,Source.den,Source.data,
    denominator,Polynomial.map_mul,Polynomial.map_pow,eval_mul,and_self]

theorem equation_spec {s : Source} (h : Agrees s) (m : s.branches) :
    ∃ c : ℚ, c ≠ 0 ∧ (equation s).map rat = C c * reduced s.data := by
  have hd (i : ℕ) (hi : i ∈ range 295) : (rat ∘ D s) i ≠ 0 := by
    rw [Function.comp_apply,(sample s i).2]
    exact h.grid i (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨hc,e⟩ := formula _ (rat ∘ N s) _ hd
  refine ⟨_,hc,?_⟩
  rw [equation,map_polynomial,e,interpolation (h.factors (h.orders m)) h.grid]
  simp only [Function.comp_apply,(sample _ _).1,(sample _ _).2]

end SU8.GridInterpolant
