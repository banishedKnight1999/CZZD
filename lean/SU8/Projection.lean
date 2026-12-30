import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Appendix C.2 — recovery from a cubic multiplication matrix

Normalize the cubic to be monic. The residue of the squared marker in
the quotient by that cubic has coefficients r in ascending order.
The proof uses the nonzero (2,0) entry of the adjugate and determinant zero.
It does not assume that a common root exists, or that the other two cubic
roots are simple. The construction works over any field. The sign test is
stated over an ordered field.
-/
namespace SU8.Projection
open scoped Matrix
variable {K : Type*} [Field K]

structure Triple (K : Type*) where
  a : K
  b : K
  c : K

/-- Monic cubic. -/
def cubic (p : Triple K) (x : K) : K := p.a + x*p.b + x^2*p.c + x^3

/-- Evaluation of a reduced coefficient vector. -/
def quad (r : Triple K) (x : K) : K := r.a + x*r.b + x^2*r.c

/-- Multiply by the variable and reduce using the cubic relation. -/
def shift (p r : Triple K) : Triple K :=
  ⟨-p.a*r.c, r.a - p.b*r.c, r.b - p.c*r.c⟩

theorem shift_eval (p r : Triple K) (x : K) :
    quad (shift p r) x = x * quad r x - cubic p x * r.c := by
  simp [quad, shift, cubic]
  ring

def cols (r s t : Triple K) : Matrix (Fin 3) (Fin 3) K :=
  !![r.a, s.a, t.a; r.b, s.b, t.b; r.c, s.c, t.c]

/-- Matrix of multiplication by the reduced marker in the basis 1, c, c². -/
def mult (p r : Triple K) := cols r (shift p r) (shift p (shift p r))

/-- Cofactor row obtained by expanding along the third column. -/
def cof (r s : Triple K) : Triple K :=
  ⟨r.b*s.c - r.c*s.b, r.c*s.a - r.a*s.c, r.a*s.b - r.b*s.a⟩

def dot (u v : Triple K) : K := u.a*v.a + u.b*v.b + u.c*v.c

theorem cofactor_det (r s t : Triple K) :
    dot (cof r s) t = (cols r s t).det := by
  rw [Matrix.det_fin_three]
  simp [cols, dot, cof]
  ring

theorem cofactor_fst (r s : Triple K) : dot (cof r s) r = 0 := by
  simp [cof, dot]
  ring

theorem cofactor_snd (r s : Triple K) : dot (cof r s) s = 0 := by
  simp [cof, dot]
  ring

def lin (x y : K) (r : Triple K) := r.a + x*r.b + y*r.c

theorem normalize_row {u v : Triple K} (hu : u.a ≠ 0) (h : dot u v = 0) :
    lin (u.b/u.a) (u.c/u.a) v = 0 := by
  unfold lin
  unfold dot at h
  field_simp
  linear_combination h

theorem two_by_two {r s : Triple K} (ha : (cof r s).a ≠ 0)
    {x y : K} (h : x*r.b + y*r.c = 0) (g : x*s.b + y*s.c = 0) :
    x = 0 ∧ y = 0 := by
  change r.b*s.c - r.c*s.b ≠ 0 at ha
  constructor
  · apply (mul_eq_zero.mp (show (r.b*s.c - r.c*s.b)*x = 0 from ?_)).resolve_left ha
    linear_combination s.c*h - r.c*g
  · apply (mul_eq_zero.mp (show (r.b*s.c - r.c*s.b)*y = 0 from ?_)).resolve_left ha
    linear_combination r.b*g - s.b*h

theorem residual (p r : Triple K) {x y : K} (h : lin x y r = 0)
    (g : lin x y (shift p r) = 0) :
    (y - x^2)*r.b + (-(p.a + x*p.b + y*p.c + x*y))*r.c = 0 := by
  simp only [lin, shift] at h g
  linear_combination g - x*h

/-- A nonzero cofactor and a vanishing determinant suffice for the lift. -/
theorem reconstruct {p r : Triple K} (ha : (cof r (shift p r)).a ≠ 0)
    (hd : (mult p r).det = 0) :
    let a := cof r (shift p r)
    let x := a.b/a.a
    cubic p x = 0 ∧ quad r x = 0 ∧ a.c/a.a = x^2 := by
  let s := shift p r
  let a := cof r s
  let x := a.b/a.a
  let y := a.c/a.a
  have h : lin x y r = 0 := normalize_row ha (cofactor_fst _ _)
  have g : lin x y s = 0 := normalize_row ha (cofactor_snd _ _)
  have k : lin x y (shift p s) = 0 := by
    apply normalize_row ha
    rw [cofactor_det]
    exact hd
  obtain ⟨h1,h2⟩ := two_by_two ha (residual p r h g) (residual p s g k)
  have he : y = x^2 := sub_eq_zero.mp h1
  change cubic p x = 0 ∧ quad r x = 0 ∧ y = x^2
  rw [he] at h h2
  refine ⟨?_,h,he⟩
  unfold cubic
  linear_combination -h2

theorem adj_row (p r : Triple K) :
    (mult p r).adjugate 2 0 = (cof r (shift p r)).a ∧
    (mult p r).adjugate 2 1 = (cof r (shift p r)).b := by
  rw [Matrix.adjugate_fin_three]
  simp [mult, cols, cof]
  constructor <;> ring

/-- The coordinate specified by (D.16). -/
def lift (p r : Triple K) :=
  (mult p r).adjugate 2 1 / (mult p r).adjugate 2 0

theorem lift_iff {p r : Triple K}
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0) (x : K) :
    cubic p x = 0 ∧ quad r x = 0 ↔ x = lift p r := by
  rw [(adj_row p r).1] at ha
  unfold lift
  rw [(adj_row p r).1, (adj_row p r).2]
  constructor
  · rintro ⟨hb,hr⟩
    have hg : quad (shift p r) x = 0 := by rw [shift_eval,hb,hr]; ring
    apply (eq_div_iff ha).mpr
    simp only [quad] at hr hg
    simp only [cof]
    linear_combination (shift p r).c*hr - r.c*hg
  · rintro rfl
    exact ⟨(reconstruct ha hd).1, (reconstruct ha hd).2.1⟩

/-- A remainder certificate uses an ordinary division identity. -/
def Reduction (p r : Triple K) (P₀ P₁ q : K → K) : Prop :=
  ∃ h : K → K, ∀ x, (P₀ x)^2 - q x * (P₁ x)^2 = quad r x + cubic p x * h x

theorem unique_squared_solution {p r : Triple K} {P₀ P₁ q : K → K}
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0)
    (hr : Reduction p r P₀ P₁ q) (x : K) :
    cubic p x = 0 ∧ (P₀ x)^2 - q x * (P₁ x)^2 = 0 ↔ x = lift p r := by
  obtain ⟨h,hh⟩ := hr
  rw [← lift_iff ha hd, hh]
  by_cases h' : cubic p x = 0 <;> simp [h']

/-- Recovery and sign test, including necessity even for other putative lifts. -/
theorem signed_lift {p r : Triple K} {P₀ P₁ q : K → K}
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0)
    (hr : Reduction p r P₀ P₁ q) (hn : P₁ (lift p r) ≠ 0) (x ρ : K) :
    (cubic p x = 0 ∧ ρ^2 = q x ∧ P₀ x + ρ * P₁ x = 0) ↔
    (x = lift p r ∧ ρ = -P₀ (lift p r) / P₁ (lift p r)) := by
  constructor
  · rintro ⟨hb,hq,hp⟩
    have hx := (unique_squared_solution ha hd hr x).mp
      ⟨hb, by rw [← hq]; linear_combination (P₀ x - ρ * P₁ x) * hp⟩
    subst x
    exact ⟨rfl, (eq_div_iff hn).mpr (by linear_combination hp)⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨hb,hm⟩ := (unique_squared_solution ha hd hr _).mpr rfl
    refine ⟨hb, ?_, ?_⟩
    · rw [div_pow, neg_sq]
      exact (div_eq_iff (pow_ne_zero 2 hn)).mpr (sub_eq_zero.mp hm)
    · rw [div_mul_cancel₀ _ hn, add_neg_cancel]

theorem physical_iff [LinearOrder K] [IsStrictOrderedRing K]
    {p r : Triple K} {P₀ P₁ q : K → K}
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0)
    (hr : Reduction p r P₀ P₁ q) (hn : P₁ (lift p r) ≠ 0) :
    (∃ x ρ : K, 0 < ρ ∧ cubic p x = 0 ∧ ρ^2 = q x ∧ P₀ x + ρ * P₁ x = 0) ↔
    0 < -P₀ (lift p r) / P₁ (lift p r) := by
  constructor
  · rintro ⟨x,ρ,hpos,h⟩
    exact (signed_lift ha hd hr hn x ρ).mp h |>.2 ▸ hpos
  · intro h
    exact ⟨_,_,h,(signed_lift ha hd hr hn _ _).mpr ⟨rfl,rfl⟩⟩

/-- For the cubic multiplication matrix the last cofactor row determines all rows. -/
theorem adjugate_formula (p r : Triple K) :
    let h := cof r (shift p r)
    (mult p r).adjugate =
      !![h.c + p.c*h.b + p.b*h.a, -p.a*h.a, -p.a*h.b;
         h.b + p.c*h.a, h.c + p.c*h.b, -p.a*h.a - p.b*h.b;
         h.a, h.b, h.c] := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mult, cols, cof, shift] <;> ring

theorem minor_square_one (p r : Triple K) :
    let h := cof r (shift p r)
    h.a*h.c - h.b^2 = -r.c*(mult p r).det := by
  simp [mult, cols, cof, shift, Matrix.det_fin_three]
  ring

theorem minor_square_two (p r : Triple K) :
    let h := cof r (shift p r)
    (h.c + p.c*h.b + p.b*h.a)*h.c + p.a*h.b*h.a =
      (r.a - p.b*r.c)*(mult p r).det := by
  simp [mult, cols, cof, shift, Matrix.det_fin_three]
  ring

/-- A nonzero adjugate at a zero of the determinant forces precisely the
cofactor needed in (D.16) to be nonzero. -/
theorem denominator_ne_zero {p r : Triple K} (hd : (mult p r).det = 0)
    (hne : (mult p r).adjugate ≠ 0) : (mult p r).adjugate 2 0 ≠ 0 := by
  rw [(adj_row p r).1]
  intro ha
  have hb := minor_square_one p r
  have hc := minor_square_two p r
  dsimp only at hb hc
  rw [ha,hd] at hb
  have hbb : (cof r (shift p r)).b = 0 := by simpa using hb
  rw [ha,hbb,hd] at hc
  have hcc : (cof r (shift p r)).c = 0 := by simpa using hc
  apply hne
  rw [adjugate_formula]
  simp [ha,hbb,hcc]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

open Polynomial

/-- Polynomial Jacobi formula, checked directly in dimension three. -/
theorem det_first_variation (M : Matrix (Fin 3) (Fin 3) K[X]) (z : K) :
    eval z (derivative M.det) =
      ∑ i, ∑ j, ((evalRingHom z).mapMatrix M).adjugate j i * eval z (derivative (M i j)) := by
  have hev (f : K[X]) : evalRingHom z f = eval z f := rfl
  rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  simp [Fin.sum_univ_succ, derivative_mul, RingHom.mapMatrix_apply, hev]
  ring

/-- A simple determinant zero suffices. No assumption on the rank or cofactors
of the matrix at that zero is required. -/
theorem denominator_of_simple {M : Matrix (Fin 3) (Fin 3) K[X]} {p r : Triple K} {z : K}
    (hm : (evalRingHom z).mapMatrix M = mult p r)
    (hz : eval z M.det = 0) (hs : eval z (derivative M.det) ≠ 0) :
    (mult p r).det = 0 ∧ (mult p r).adjugate 2 0 ≠ 0 := by
  have hd : (mult p r).det = 0 := by rw [← hm, ← RingHom.map_det]; exact hz
  refine ⟨hd, denominator_ne_zero hd ?_⟩
  intro h
  apply hs
  rw [det_first_variation,hm,h]
  simp

/-- Theorem D.2, finite input-line inference after specialization.
A polynomial matrix family (for instance with denominators cleared locally)
is an explicit witness of simplicity. -/
theorem unique_of_simple {M : Matrix (Fin 3) (Fin 3) K[X]} {p r : Triple K}
    {z : K} {P₀ P₁ q : K → K}
    (hm : (evalRingHom z).mapMatrix M = mult p r)
    (hz : eval z M.det = 0) (hs : eval z (derivative M.det) ≠ 0)
    (hr : Reduction p r P₀ P₁ q) :
    ∃! x, cubic p x = 0 ∧ (P₀ x)^2 - q x * (P₁ x)^2 = 0 := by
  obtain ⟨hd,ha⟩ := denominator_of_simple hm hz hs
  exact ⟨lift p r, (unique_squared_solution ha hd hr _).mpr rfl,
    fun x h => (unique_squared_solution ha hd hr x).mp h⟩

section Sampling

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- (D.6), quotient by the antipodal involution. -/
def slope (x : K) := x - 1/x

theorem slope_mono : StrictMonoOn (slope : K → K) (Set.Ioi 0) := by
  intro a ha b _ hab
  exact sub_lt_sub hab (one_div_lt_one_div_of_lt ha hab)

theorem slope_spinor {u v : K} (hu : 0 < u) (hv : 0 < v) :
    slope (v/u) = (v^2-u^2)/(u*v) := by
  unfold slope
  field_simp
  ring

theorem slope_relation {t : K} (ht : t ≠ 0) :
    (t+1/t)^2 = (slope t)^2 + 4 ∧ slope (-1/t) = slope t := by
  unfold slope
  constructor
  · field_simp
    ring
  · simp only [neg_div, one_div, inv_neg, inv_inv]
    ring

omit [IsStrictOrderedRing K] in
/-- Proposition D.1 trial budget. A set of 442 distinct trial ratios always
contains 295 legal nodes and three disjoint legal check nodes. -/
theorem sampling_budget (trials : Finset K) (count : trials.card = 442)
    (R : K[X]) (hne : R ≠ 0) (hd : R.natDegree ≤ 144) :
    ∃ nodes extra : Finset K, nodes.card = 295 ∧ extra.card = 3 ∧
      Disjoint nodes extra ∧
      ∀ t ∈ nodes ∪ extra, t ∈ trials ∧ eval t R ≠ 0 := by
  classical
  let bad := trials.filter (fun t => eval t R = 0)
  have hb : bad.card ≤ 144 := by
    have ht : bad ⊆ R.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card ht).trans
      (R.roots.toFinset_card_le.trans ((Polynomial.card_roots' R).trans hd))
  have hp : bad ⊆ trials := Finset.filter_subset _ _
  have ht := Finset.card_sdiff_add_card_eq_card hp
  have hc : 298 ≤ (trials \ bad).card := by omega
  obtain ⟨good,hg,hcnt⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨nodes,hn,hcc⟩ := Finset.exists_subset_card_eq (show 295 ≤ good.card by omega)
  have hr := Finset.card_sdiff_add_card_eq_card hn
  refine ⟨nodes,good \ nodes,hcc,by omega,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi
  · intro t ht'
    have hx : t ∈ good := (Finset.mem_union.mp ht').elim
      (fun h => hn h) (fun h => (Finset.mem_sdiff.mp h).1)
    obtain ⟨hs,hb'⟩ := Finset.mem_sdiff.mp (hg hx)
    exact ⟨hs,fun hz => hb' (Finset.mem_filter.mpr ⟨hs,hz⟩)⟩

/-- Auxiliary interpolation on a set of slope nodes. Values are taken in a common scale and divided
by the 294th powers of the nonzero homogeneous denominators. -/
theorem projection_interpolation {nodes : Finset K} (hc : nodes.card = 295)
    (hp : ∀ x ∈ nodes, 0 < x) (f : K[X]) (hd : f.natDegree ≤ 294)
    (values : K → K) (hv : ∀ i ∈ nodes, eval (slope i) f = values i) :
    f = Lagrange.interpolate nodes slope values := by
  have hi : Set.InjOn slope (nodes : Set K) := by
    intro i h j g he
    exact slope_mono.injOn (hp i h) (hp j g) he
  have hlt : f.natDegree < nodes.card := by omega
  apply Lagrange.eq_interpolate_of_eval_eq values hi _ hv
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)

end Sampling

/-- Simple zeros are preserved when clearing factors
provided those factors are units at the chosen node. -/
theorem simple_transfer {S D A B : K[X]} {z : K}
    (hid : S * A = D * B) (ha : eval z A ≠ 0) (hb : eval z B ≠ 0)
    (hs : eval z S = 0) (hs' : eval z (derivative S) ≠ 0) :
    eval z D = 0 ∧ eval z (derivative D) ≠ 0 := by
  have hx := congrArg (eval z) hid
  rw [eval_mul, eval_mul, hs, zero_mul] at hx
  have hd := (mul_eq_zero.mp hx.symm).resolve_right hb
  refine ⟨hd, ?_⟩
  intro hz
  have hy := congrArg (fun f : K[X] => eval z (derivative f)) hid
  simp only [derivative_mul, eval_add, eval_mul, hz, hd, hs, zero_mul, add_zero] at hy
  exact mul_ne_zero hs' ha hy

/-- From the simple projected root, a local polynomial matrix identity,
the remainder relation and a nonzero odd marker coefficient, derive
both the unique squared lift and the exact positive-branch criterion. -/
theorem projection_to_physical [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix (Fin 3) (Fin 3) K[X]} {p r : Triple K}
    {S A B : K[X]} {z : K} {P₀ P₁ q : K → K}
    (hid : S * A = M.det * B) (ha : eval z A ≠ 0) (hb : eval z B ≠ 0)
    (hs : eval z S = 0) (hs' : eval z (derivative S) ≠ 0)
    (hm : (evalRingHom z).mapMatrix M = mult p r)
    (hr : Reduction p r P₀ P₁ q)
    (hn : ∀ x, cubic p x = 0 → P₁ x ≠ 0) :
    (mult p r).adjugate 2 0 ≠ 0 ∧
    (∃! x, cubic p x = 0 ∧ (P₀ x)^2 - q x * (P₁ x)^2 = 0) ∧
    ((∃ x ρ : K, 0 < ρ ∧ cubic p x = 0 ∧ ρ^2 = q x ∧ P₀ x + ρ * P₁ x = 0) ↔
       0 < -P₀ (lift p r) / P₁ (lift p r)) := by
  obtain ⟨hz, hd⟩ := simple_transfer hid ha hb hs hs'
  obtain ⟨hdet, hpiv⟩ := denominator_of_simple hm hz hd
  have hx := ((lift_iff hpiv hdet _).mpr rfl).1
  exact ⟨hpiv,unique_of_simple hm hz hd hr,physical_iff hpiv hdet hr (hn _ hx)⟩

end SU8.Projection
