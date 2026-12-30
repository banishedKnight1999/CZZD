import SU8.Projection

/-! # The reduced selection polynomial of Appendix C.2

The numerator is P times the product A of a quartic resultant with its
conjugate. The denominator is Q⁸ E². The factor identities give the
degree, interpolation formula and ordered real-root selection rule.
ExactBranches and ExactFrames establish the hypotheses for the proxy. -/
noncomputable section
namespace SU8.Algorithm
open Polynomial

variable {K : Type*} [Field K]

structure Data (K : Type*) [Field K] where
  P : K[X]
  A : K[X]
  Q : K[X]
  E : K[X]

variable (d : Data K)

def denominator := d.Q ^ 8 * d.E ^ 2
def intermediate := d.P / (d.Q ^ 6 * d.E ^ 2)
def reduced := (d.P * d.A) / denominator d

structure Factors (d : Data K) : Prop where
  degP : d.P.natDegree = 630
  degA : d.A.natDegree = 24
  degQ : d.Q.natDegree = 36
  degE : d.E.natDegree = 36
  first : d.Q ^ 6 * d.E ^ 2 ∣ d.P
  second : denominator d ∣ d.P * d.A

variable {d}

theorem nonzero (h : Factors d) :
    d.P ≠ 0 ∧ d.A ≠ 0 ∧ d.Q ≠ 0 ∧ d.E ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    have t := h.degP
    simp [e] at t
  · intro e
    have t := h.degA
    simp [e] at t
  · intro e
    have t := h.degQ
    simp [e] at t
  · intro e
    have t := h.degE
    simp [e] at t

theorem denominator_nonzero (h : Factors d) : denominator d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (nonzero h).2.2.1) (pow_ne_zero _ (nonzero h).2.2.2)

theorem exact_division (h : Factors d) :
    reduced d * denominator d = d.P * d.A := by
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' (denominator_nonzero h) h.second

theorem reduced_nonzero (h : Factors d) : reduced d ≠ 0 := by
  intro e
  have t := exact_division h
  rw [e, zero_mul] at t
  exact mul_ne_zero (nonzero h).1 (nonzero h).2.1 t.symm

theorem intermediate_degree (h : Factors d) : (intermediate d).natDegree = 342 := by
  obtain ⟨hp, _, hq, he⟩ := nonzero h
  have hf := mul_ne_zero (pow_ne_zero 6 hq) (pow_ne_zero 2 he)
  have ht : d.Q ^ 6 * d.E ^ 2 * intermediate d = d.P :=
    EuclideanDomain.mul_div_cancel' hf h.first
  have hi : intermediate d ≠ 0 := by
    intro e
    rw [e, mul_zero] at ht
    exact hp ht.symm
  have hd := congrArg natDegree ht
  rw [natDegree_mul hf hi, natDegree_mul (pow_ne_zero 6 hq) (pow_ne_zero 2 he),
      natDegree_pow, natDegree_pow, h.degP, h.degQ, h.degE] at hd
  omega

theorem second_division (h : Factors d) :
    reduced d * d.Q ^ 2 = intermediate d * d.A := by
  have hq := (nonzero h).2.2.1
  have he := (nonzero h).2.2.2
  have hf := mul_ne_zero (pow_ne_zero 6 hq) (pow_ne_zero 2 he)
  have ht : d.Q ^ 6 * d.E ^ 2 * intermediate d = d.P :=
    EuclideanDomain.mul_div_cancel' hf h.first
  apply mul_left_cancel₀ hf
  rw [← mul_assoc _ (intermediate d) _, ht, ← exact_division h, denominator]
  ring

/-- No degree bound on the quotient is assumed. -/
theorem exact_degree (h : Factors d) : (reduced d).natDegree = 294 := by
  obtain ⟨hp, ha, hq, he⟩ := nonzero h
  have t := congrArg natDegree (exact_division h)
  rw [natDegree_mul (reduced_nonzero h) (denominator_nonzero h), natDegree_mul hp ha,
      denominator, natDegree_mul (pow_ne_zero 8 hq) (pow_ne_zero 2 he),
      natDegree_pow, natDegree_pow, h.degP, h.degA, h.degQ, h.degE] at t
  omega

theorem evaluate (h : Factors d) {z : K} (hz : eval z (denominator d) ≠ 0) :
    eval z (reduced d) = eval z d.P * eval z d.A / eval z (denominator d) := by
  apply (eq_div_iff hz).2
  rw [← eval_mul, exact_division h, eval_mul]

/-- Eq. (C.23), on the integer nodes 0 through 294. -/
theorem interpolation [CharZero K] (h : Factors d)
    (hs : ∀ i : ℕ, i ≤ 294 → eval (i : K) (denominator d) ≠ 0) :
    reduced d = Lagrange.interpolate (Finset.range 295) (fun i : ℕ => (i : K))
      (fun i => eval (i : K) d.P * eval (i : K) d.A / eval (i : K) (denominator d)) := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (Nat.cast_injective (R := K)).injOn
  · have hd : (reduced d).natDegree < (Finset.range 295).card := by
      rw [exact_degree h, Finset.card_range]
      decide
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hd)
  · intro i hi
    exact evaluate h (hs i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem no_common_zero {f g : K[X]} (hc : IsCoprime f g) {z : K}
    (hf : eval z f = 0) : eval z g ≠ 0 := by
  obtain ⟨a,b,hab⟩ := hc
  intro hg
  have t := congrArg (eval z) hab
  simp only [eval_add, eval_mul, eval_one, hf, hg, mul_zero, add_zero] at t
  exact zero_ne_one t

/-- Coprimality excludes both false real roots and multiple roots. -/
theorem root_iff (h : Factors d) (hc : IsCoprime (reduced d) d.A)
    {z : K} (hz : eval z (denominator d) ≠ 0) :
    eval z (reduced d) = 0 ↔ eval z d.P = 0 := by
  have t := congrArg (eval z) (exact_division h)
  simp only [eval_mul] at t
  constructor
  · intro hr
    rw [hr, zero_mul] at t
    exact (mul_eq_zero.mp t.symm).resolve_right (no_common_zero hc hr)
  · intro hp
    rw [hp, zero_mul] at t
    exact (mul_eq_zero.mp t).resolve_right hz

theorem simple_root (hs : IsCoprime (reduced d) (derivative (reduced d))) {z : K}
    (hr : eval z (reduced d) = 0) : eval z (derivative (reduced d)) ≠ 0 :=
  no_common_zero hs hr

variable [LinearOrder K]

section SignTest
variable [IsStrictOrderedRing K]

/-- Obtain the unique cubic solution and its sign test from a reduced root. -/
theorem recover (h : Factors d) (ha : IsCoprime (reduced d) d.A)
    (hs : IsCoprime (reduced d) (derivative (reduced d)))
    {z : K} (hz : eval z (denominator d) ≠ 0) (hr : eval z (reduced d) = 0)
    {M : Matrix (Fin 3) (Fin 3) K[X]} {p r : Projection.Triple K}
    {P₀ P₁ q : K → K} (hm : (evalRingHom z).mapMatrix M = Projection.mult p r)
    {u v : K[X]} (hid : d.P * u = M.det * v)
    (hu : eval z u ≠ 0) (hv : eval z v ≠ 0)
    (hd : Projection.Reduction p r P₀ P₁ q)
    (hn : ∀ x, Projection.cubic p x = 0 → P₁ x ≠ 0) :
    (Projection.mult p r).adjugate 2 0 ≠ 0 ∧
    (∃! x, Projection.cubic p x = 0 ∧ (P₀ x)^2 - q x * (P₁ x)^2 = 0) ∧
    ((∃ x ρ : K, 0 < ρ ∧ Projection.cubic p x = 0 ∧ ρ^2 = q x ∧ P₀ x + ρ * P₁ x = 0) ↔
       0 < -P₀ (Projection.lift p r) / P₁ (Projection.lift p r)) := by
  obtain ⟨hp,hp'⟩ := Projection.simple_transfer (exact_division h) hz
    (no_common_zero ha hr) hr (simple_root hs hr)
  exact Projection.projection_to_physical hid hu hv hp hp' hm hd hn

end SignTest

def rootsOf (d : Data K) := (reduced d).roots.toFinset

theorem root_count (h : Factors d) : (rootsOf d).card ≤ 294 := by
  rw [← exact_degree h]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

open Classical in
def accepted (d : Data K) (passes : K → Prop) := (rootsOf d).filter passes

/-- Pick the least passing real root. Existence is supplied by the basis
argument. This bound is on roots tested, independently of the predicate. -/
theorem deterministic (h : Factors d) (passes : K → Prop)
    (hc : IsCoprime (reduced d) d.A) (hn : ∀ z : K, eval z (denominator d) ≠ 0)
    (hex : ∃ t, eval t d.P = 0 ∧ passes t) :
    (rootsOf d).card ≤ 294 ∧
    ∃ z : K, eval z (reduced d) = 0 ∧ passes z ∧
      ∀ y, eval y (reduced d) = 0 → passes y → z ≤ y := by
  classical
  have mem (x : K) : x ∈ accepted d passes ↔ eval x (reduced d) = 0 ∧ passes x := by
    unfold accepted rootsOf
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots (reduced_nonzero h)]
    rfl
  obtain ⟨t,ht,hp⟩ := hex
  have ht' := (mem t).mpr ⟨(root_iff h hc (hn t)).mpr ht, hp⟩
  let s := accepted d passes
  have he : s.Nonempty := ⟨t,ht'⟩
  refine ⟨root_count h, s.min' he, ((mem _).mp (s.min'_mem he)).1,
     ((mem _).mp (s.min'_mem he)).2, ?_⟩
  intro y hy hpass
  exact s.min'_le y ((mem y).mpr ⟨hy,hpass⟩)

end SU8.Algorithm
