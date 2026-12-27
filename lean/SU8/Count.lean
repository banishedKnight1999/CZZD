import SU8.BitCost
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Basic

/-!
# Exact Sturm ranks for the elementary cost model

Signed remainders are computed over the source field. The proofs count
distinct real roots in half-open intervals, hence a query exactly equal
to a root is counted on the correct side. All root sets used in the proof
are absent from the executable signed-remainder and variation routines.
-/

namespace SU8.Count
open Polynomial Filter SU8.BitCost
open scoped Topology
noncomputable section

def sign (a : ℝ) : ℤ := if a < 0 then -1 else if 0 < a then 1 else 0

theorem sign_zero {a : ℝ} : sign a = 0 ↔ a = 0 := by
  unfold sign
  split_ifs <;> norm_num <;> linarith

theorem sign_local (p : ℝ[X]) {x : ℝ} (hp : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sign (p.eval y) = sign (p.eval x) := by
  rcases lt_or_gt_of_ne hp with h|h
  · filter_upwards [p.continuousAt.eventually (gt_mem_nhds h)] with y hy
    change p.eval y < 0 at hy
    simp [sign,h,hy]
  · filter_upwards [p.continuousAt.eventually (lt_mem_nhds h)] with y hy
    change 0 < p.eval y at hy
    simp [sign,h,hy,not_lt_of_ge h.le,not_lt_of_ge hy.le]

def changeAt (a b : ℤ) : ℕ :=
  if (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) then 1 else 0

def value (x : ℝ) (p : ℝ[X]) := sign (p.eval x)

def V (x : ℝ) (ps : List ℝ[X]) := variations 0 (ps.map (value x))

theorem front {a b : ℤ} (hb : b ≠ 0) (l : List ℤ) :
    variations 0 (a::b::l) = changeAt a b + variations 0 (b::l) := by
  by_cases h : a = 0 <;> simp [variations,h,hb,changeAt]

theorem cross {a b c : ℤ} (h : (a < 0 ∧ 0 < c) ∨ (0 < a ∧ c < 0))
    (l : List ℤ) : variations 0 (a::b::c::l) = 1 + variations 0 (c::l) := by
  have hc : c ≠ 0 := by omega
  by_cases hb : b = 0
  · rw [hb]
    simp only [variations,if_pos rfl]
    split_ifs <;> omega
  · rw [front hb, front hc,← Nat.add_assoc]
    congr 1
    unfold changeAt
    split_ifs <;> omega

/-- The two neighbours of a zero internal entry have opposite signs.
The last member has no real zero; it need not be a constant. -/
def Chain : ℝ[X] → List ℝ[X] → Prop
  | p, [] => ∀ x, p.eval x ≠ 0
  | p, q::l => Chain q l ∧
      ∀ x, q.eval x = 0 → ∃ r t, l = r::t ∧ p.eval x * r.eval x < 0

theorem nonadjacent {p q : ℝ[X]} {l : List ℝ[X]} (h : Chain p (q::l))
    {x : ℝ} (hx : p.eval x = 0) : q.eval x ≠ 0 := by
  intro hq
  rw [Chain] at h
  obtain ⟨r,_,_,hr⟩ := h.2 x hq
  simp [hx] at hr

theorem locally_stable {p : ℝ[X]} {l : List ℝ[X]} (h : Chain p l)
    {x : ℝ} (hp : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, V y (p::l) = V x (p::l) := by
  induction hn : l.length using Nat.strong_induction_on generalizing p l with
  | h n ih =>
    cases l with
    | nil => simp [V,variations]
    | cons q l =>
      rw [Chain] at h
      by_cases hq : q.eval x = 0
      · obtain ⟨r,t,rfl,hr⟩ := h.2 x hq
        have hnz : r.eval x ≠ 0 := by intro e;rw [e,mul_zero] at hr;exact (lt_irrefl _ hr)
        have hop : (value x p < 0 ∧ 0 < value x r) ∨ (0 < value x p ∧ value x r < 0) := by
          rcases mul_neg_iff.mp hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
            simp [value,sign,h₁,h₂,not_lt_of_ge h₁.le,not_lt_of_ge h₂.le]
        have aux := ih t.length (by simp at hn;omega) (p:=r) (l:=t)
          ((show Chain r t ∧ _ from by simpa only [Chain] using h.1).1) hnz rfl
        filter_upwards [aux,sign_local p hp,sign_local r hnz] with y hy hpy hry
        change value y p = value x p at hpy
        change value y r = value x r at hry
        simp only [V,List.map_cons] at hy ⊢
        rw [cross (b:=value y q) (by rw [hpy,hry];exact hop),cross hop,hy]
      · have aux := ih l.length (by simp at hn;omega) h.1 hq rfl
        filter_upwards [aux,sign_local p hp,sign_local q hq] with y hy hpy hqy
        change value y p = value x p at hpy
        change value y q = value x q at hqy
        have ne : value x q ≠ 0 := mt sign_zero.mp hq
        simp only [V,List.map_cons] at hy ⊢
        rw [front (show value y q ≠ 0 by rw [hqy];exact ne),front ne,hy,hpy,hqy]


theorem sign_change (u v : ℝ) :
    changeAt (sign u) (sign v) = if u*v < 0 then 1 else 0 := by
  have n (a : ℝ) : sign a < 0 ↔ a < 0 := by
    unfold sign
    split_ifs <;> norm_num <;> linarith
  have m (a : ℝ) : 0 < sign a ↔ 0 < a := by
    unfold sign
    split_ifs <;> norm_num <;> linarith
  simp only [changeAt,n,m,mul_neg_iff,or_comm]

/-- A root contributes one variation immediately to its left and none
at the root itself. Certified queries at exact endpoints are allowed. -/
theorem root_jump {p : ℝ[X]} {l : List ℝ[X]} (h : Chain p (p.derivative::l))
    {x : ℝ} (hx : p.eval x = 0) :
    ∀ᶠ y in 𝓝 x, V y (p::p.derivative::l) =
      V x (p::p.derivative::l) + if y < x then 1 else 0 := by
  have hd := nonadjacent h hx
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot.mpr hx : X - C x ∣ p)
  have hdx : p.derivative.eval x = g.eval x := by
    rw [hg,derivative_mul]
    simp
  have hgpos : 0 < (g * p.derivative).eval x := by
    rw [eval_mul,← hdx]
    exact mul_self_pos.mpr hd
  rw [Chain] at h
  filter_upwards [locally_stable h.1 hd, sign_local p.derivative hd,
    (g*p.derivative).continuousAt.eventually (lt_mem_nhds hgpos)] with y hy hdy hgy
  change 0 < (g*p.derivative).eval y at hgy
  have htest : p.eval y * p.derivative.eval y < 0 ↔ y < x := by
    have he : p.eval y = (y-x)*g.eval y := by rw [hg,eval_mul,eval_sub,eval_X,eval_C]
    rw [he,mul_assoc,← eval_mul,mul_neg_iff]
    rw [eval_mul] at hgy
    simp [hgy,not_lt_of_ge hgy.le]
  have hdy' : value y p.derivative ≠ 0 :=
    hdy.trans_ne (mt sign_zero.mp hd)
  simp only [V,List.map_cons] at hy ⊢
  rw [front hdy', front (show value x p.derivative ≠ 0 from mt sign_zero.mp hd),hy]
  unfold value
  simp only [sign_change,htest,hx,zero_mul,if_neg (lt_irrefl _),zero_add,add_comm]

def before (s : Finset ℝ) (x : ℝ) := ∑ z ∈ s, if z ≤ x then 1 else (0:ℕ)

theorem before_le {s : Finset ℝ} {x y : ℝ} (hxy : x ≤ y) :
    before s x ≤ before s y := by
  apply Finset.sum_le_sum
  intro z _
  split_ifs <;> first | exact le_rfl | decide | linarith

theorem before_rank {s : Finset ℝ} {x y : ℝ} (hy : y ∈ s) :
    before s x < before s y ↔ x < y := by
  constructor
  · intro h
    exact lt_of_not_ge (fun he => (not_lt_of_ge (before_le he)) h)
  · intro h
    apply Finset.sum_lt_sum
    · intro z _
      split_ifs <;> first | exact le_rfl | decide | linarith
    · exact ⟨y,hy,by simp [not_le.mpr h]⟩

theorem before_local (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, before s y + (if x ∈ s ∧ y < x then 1 else 0) = before s x := by
  have away (t : Finset ℝ) (hn : x ∉ t) :
      ∀ᶠ y in 𝓝 x, before t y = before t x := by
    have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ t, z ≤ y ↔ z ≤ x := by
      rw [eventually_all_finset]
      intro z hz
      rcases lt_or_gt_of_ne (show z ≠ x by rintro rfl;contradiction) with hl|hr
      · filter_upwards [lt_mem_nhds hl] with y hy
        exact iff_of_true (le_of_lt hy) hl.le
      · filter_upwards [gt_mem_nhds hr] with y hy
        exact iff_of_false (not_le.mpr hy) (not_le.mpr hr)
    filter_upwards [h] with y hy
    exact Finset.sum_congr rfl (fun z hz => by simp only [hy z hz])
  by_cases hx : x ∈ s
  · filter_upwards [away (s.erase x) (by simp)] with y hy
    have aux (z : ℝ) : before s z = (if x ≤ z then 1 else 0) + before (s.erase x) z :=
      (Finset.add_sum_erase _ _ hx).symm
    rw [aux y,aux x,hy]
    simp only [hx,true_and,if_pos (le_refl x)]
    rcases lt_or_ge y x with h|h
    · rw [if_pos h,if_neg (not_le.mpr h)];omega
    · rw [if_neg (not_lt.mpr h),if_pos h];omega
  · filter_upwards [away s hx] with y hy
    simp [hx,hy]

/-- Sturm theorem in additive form with distinct real roots. -/
theorem sturm_constant {p : ℝ[X]} {l : List ℝ[X]} (hp : p ≠ 0)
    (h : Chain p (p.derivative::l)) (x y : ℝ) :
    V x (p::p.derivative::l) + before p.roots.toFinset x =
      V y (p::p.derivative::l) + before p.roots.toFinset y := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f:=fun z => V z (p::p.derivative::l) + before p.roots.toFinset z) ?_ x y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hm : z ∈ p.roots.toFinset ↔ p.eval z = 0 := by
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot]
  by_cases hz : p.eval z = 0
  · filter_upwards [root_jump h hz,before_local p.roots.toFinset z] with w hw hb
    simp only [hm,hz,true_and] at hb
    omega
  · filter_upwards [locally_stable h hz,before_local p.roots.toFinset z] with w hw hb
    simp [hm,hz] at hb
    simp [hw,hb]


/-! ## Square-free reduction under embedding

An explicit Bézout identity after specialization is enough. This avoids
assuming that a gcd operation commutes definitionally with extension of
the coefficient field. -/

theorem simple_factor {p d r : ℝ[X]} (hp : p ≠ 0) (hprod : d * r = p)
    (hdiv : d ∣ p.derivative) (hbez : ∃ a b, d = p*a+p.derivative*b)
    (x : ℝ) (hx : p.IsRoot x) :
    r.IsRoot x ∧ ¬r.derivative.IsRoot x := by
  have hn : d*r ≠ 0 := by rw [hprod];exact hp
  have hd := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  have hp' : p.derivative ≠ 0 := by
    intro he
    have hc := eq_C_of_derivative_eq_zero he
    rw [IsRoot,hc,eval_C] at hx
    exact hp (by rw [hc,hx,map_zero])
  have hu : d.rootMultiplicity x ≤ p.derivative.rootMultiplicity x :=
    (le_rootMultiplicity_iff hp').2 ((d.pow_rootMultiplicity_dvd x).trans hdiv)
  have hl : p.derivative.rootMultiplicity x ≤ d.rootMultiplicity x := by
    apply (le_rootMultiplicity_iff hd).2
    obtain ⟨a,b,h⟩ := hbez
    rw [h]
    apply dvd_add
    · apply dvd_mul_of_dvd_left
      rw [← le_rootMultiplicity_iff hp,derivative_rootMultiplicity_of_root hx]
      omega
    · exact dvd_mul_of_dvd_left (p.derivative.pow_rootMultiplicity_dvd x) _
  have hs := rootMultiplicity_mul (x:=x) hn
  rw [hprod] at hs
  have hpos := (rootMultiplicity_pos hp).2 hx
  rw [derivative_rootMultiplicity_of_root hx] at hu hl
  have hm : r.rootMultiplicity x = 1 := by omega
  have hx' := (rootMultiplicity_pos (x:=x) hr).1 (by omega)
  refine ⟨hx',fun h => ?_⟩
  have := (one_lt_rootMultiplicity_iff_isRoot hr).2 ⟨hx',h⟩
  omega

variable {K : Type} [Field K] [DecidableEq K]

def squarefreePart (p : K[X]) := p / EuclideanDomain.gcd p p.derivative

theorem squarefree_spec (σ : K →+* ℝ) {p : K[X]} (hp : p ≠ 0) :
    let P := p.map σ
    let S := (squarefreePart p).map σ
    S ≠ 0 ∧ S.natDegree ≤ P.natDegree ∧
    (∀ x, S.IsRoot x ↔ P.IsRoot x) ∧ (∀ x, S.IsRoot x → ¬S.derivative.IsRoot x) := by
  let d := EuclideanDomain.gcd p p.derivative
  have hd : d ≠ 0 := by
    intro e
    have h : d ∣ p := EuclideanDomain.gcd_dvd_left _ _
    rw [e,zero_dvd_iff] at h
    contradiction
  have hprod : d.map σ * (squarefreePart p).map σ = p.map σ := by
    rw [← Polynomial.map_mul]
    exact congrArg _ (EuclideanDomain.mul_div_cancel' hd
      (EuclideanDomain.gcd_dvd_left p p.derivative))
  have hdiv : d.map σ ∣ (p.map σ).derivative := by
    rw [derivative_map]
    exact Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right _ _)
  have hbez : ∃ a b, d.map σ = p.map σ*a+(p.map σ).derivative*b := by
    unfold d
    rw [EuclideanDomain.gcd_eq_gcd_ab,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_mul,derivative_map]
    exact ⟨_,_,rfl⟩
  have hm := (Polynomial.map_ne_zero_iff σ.injective).2 hp
  have hr := right_ne_zero_of_mul (show d.map σ * (squarefreePart p).map σ ≠ 0 by rwa [hprod])
  have red (x : ℝ) (hx : ((squarefreePart p).map σ).IsRoot x) : (p.map σ).IsRoot x := by
    rw [← hprod,IsRoot,eval_mul,show eval x ((squarefreePart p).map σ) = 0 from hx,mul_zero]
  have degreeBound := natDegree_le_of_dvd (show (squarefreePart p).map σ ∣ p.map σ from
    ⟨d.map σ,by rw [mul_comm,hprod]⟩) hm
  exact ⟨hr,degreeBound,fun x => ⟨red x,fun hx => (simple_factor hm hprod hdiv hbez x hx).1⟩,
    fun x hx => (simple_factor hm hprod hdiv hbez x (red x hx)).2⟩

/-- Signed Euclidean remainder sequence, excluding the first polynomial.
Fuel is the degree of the second polynomial plus one. -/
def tail : ℕ → K[X] → K[X] → List K[X]
  | 0,_,_ => []
  | n+1,p,q => if q = 0 then [] else q::tail n q (-(p%q))

theorem tail_length (n : ℕ) (p q : K[X]) : (tail n p q).length ≤ n := by
  induction n generalizing p q with
  | zero => simp [tail]
  | succ n ih => rw [tail];split; simp;simpa using ih q (-(p%q))

theorem tail_chain (σ : K →+* ℝ) {n : ℕ} (p q : K[X])
    (fuel : q ≠ 0 → q.natDegree < n)
    (sep : ∀ x, (q.map σ).eval x = 0 → (p.map σ).eval x ≠ 0) :
    Chain (p.map σ) ((tail n p q).map (Polynomial.map σ)) := by
  induction n generalizing p q with
  | zero =>
    have hq : q = 0 := by by_contra h; exact (Nat.not_lt_zero _ (fuel h))
    rw [tail,List.map_nil,Chain]
    exact fun x => sep x (by simp [hq])
  | succ n ih =>
    rw [tail]
    split
    next hq =>
      rw [List.map_nil,Chain]
      exact fun x => sep x (by simp [hq])
    next hq =>
      let r := -(p%q)
      have he (x : ℝ) (hx : (q.map σ).eval x = 0) :
          (r.map σ).eval x = -(p.map σ).eval x := by
        have h := congrArg (fun a => (Polynomial.map σ a).eval x)
          (EuclideanDomain.div_add_mod p q)
        simp only [Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,hx,zero_mul,zero_add] at h
        unfold r
        rw [Polynomial.map_neg,eval_neg,h]
      have hr (h : r ≠ 0) : r.natDegree < n := by
        have hlt : (p % q).degree < q.degree := EuclideanDomain.mod_lt _ hq
        have hn : p % q ≠ 0 := fun e => h (by simp [r,e])
        rw [degree_eq_natDegree hn,degree_eq_natDegree hq] at hlt
        have ht : (p%q).natDegree < q.natDegree := WithBot.coe_lt_coe.mp hlt
        rw [show r = -(p%q) from rfl,natDegree_neg]
        exact ht.trans_le (Nat.lt_succ_iff.mp (fuel hq))
      rw [List.map_cons,Chain]
      constructor
      · refine ih q r hr (fun x hx hy => ?_)
        rw [he x hy,neg_eq_zero] at hx
        exact sep x hy hx
      · intro x hx
        have hne : r ≠ 0 := by
          intro e
          have h := he x hx
          simp [e] at h
          exact sep x hx h
        change ∃ r' t, (tail n q r).map (Polynomial.map σ) = r'::t ∧ _
        cases n with
        | zero => exact (Nat.not_lt_zero _ (hr hne)).elim
        | succ m =>
          rw [tail,if_neg hne,List.map_cons]
          refine ⟨_,_,rfl,?_⟩
          rw [he x hx,mul_neg,neg_lt_zero]
          exact mul_self_pos.mpr (sep x hx)


def sequence (p : K[X]) : List K[X] :=
  let s := squarefreePart p
  s :: tail (s.derivative.natDegree+1) s s.derivative

theorem sequence_length (σ : K →+* ℝ) {p : K[X]} (hp : p ≠ 0) :
    (sequence p).length ≤ p.natDegree + 2 := by
  have h := (squarefree_spec σ hp).2.1
  rw [natDegree_map_eq_of_injective σ.injective,natDegree_map_eq_of_injective σ.injective] at h
  have he := natDegree_derivative_le (squarefreePart p)
  have ht := tail_length ((squarefreePart p).derivative.natDegree+1)
    (squarefreePart p) (squarefreePart p).derivative
  simp only [sequence,List.length_cons]
  omega

theorem whole_sequence (σ : K →+* ℝ) {p : K[X]} (hp : p ≠ 0) (x y : ℝ) :
    let ps := (sequence p).map (Polynomial.map σ)
    let roots := (p.map σ).roots.toFinset
    V x ps + before roots x = V y ps + before roots y := by
  let s := squarefreePart p
  let S := s.map σ
  have hm := (Polynomial.map_ne_zero_iff σ.injective).2 hp
  obtain ⟨hs,_,hiff,hsep⟩ := squarefree_spec σ hp
  have he : (p.map σ).roots.toFinset = S.roots.toFinset := by
    ext z
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots hm,mem_roots hs,hiff]
  have aux : ∀ z, (s.derivative.map σ).eval z = 0 → (s.map σ).eval z ≠ 0 := by
    intro z hz hz'
    rw [← derivative_map] at hz
    exact hsep z hz' hz
  have h := tail_chain σ (n:=s.derivative.natDegree+1) s s.derivative
    (fun _ => Nat.lt_succ_self _) aux
  change V x (S :: _) + before _ x = V y (S :: _) + before _ y
  rw [he]
  by_cases hq : s.derivative = 0
  · have hno (z : ℝ) : S.eval z ≠ 0 := aux z (by simp [hq])
    have her : S.roots.toFinset = ∅ := by
      ext z
      simp [mem_roots hs,IsRoot,hno]
    rw [tail,if_pos hq,List.map_nil,her]
    simp [V,variations,before]
  · have eq : tail (s.derivative.natDegree+1) s s.derivative =
        s.derivative :: tail s.derivative.natDegree s.derivative (-(s % s.derivative)) :=
      by rw [tail,if_neg hq]
    rw [eq,List.map_cons,← derivative_map] at h
    rw [eq,List.map_cons,← derivative_map]
    exact sturm_constant hs h x y

def coeffPoly : List ℤ → ℚ[X]
  | [] => 0
  | a::l => C (a:ℚ) + X * coeffPoly l

abbrev embed : ℚ →+* ℝ := Rat.castHom ℝ

theorem coeffPoly_eval (l : List ℤ) (x : ℝ) :
    ((coeffPoly l).map embed).eval x = horner x l := by
  induction l with
  | nil => simp [coeffPoly,horner]
  | cons a l ih => simp [coeffPoly,horner,ih,embed] at *

theorem coeffPoly_ne {l : List ℤ} (hn : ∃ a ∈ l, a ≠ 0) : coeffPoly l ≠ 0 := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    intro he
    rw [coeffPoly] at he
    have hh := congrArg (eval (0:ℚ)) he
    simp at hh
    subst a
    simp only [Int.cast_zero,map_zero,zero_add] at he
    obtain ⟨b,hb,hb'⟩ := hn
    exact ih ⟨b,(List.mem_cons.mp hb).resolve_left hb',hb'⟩ ((mul_eq_zero.mp he).resolve_left X_ne_zero)

def ratSign (a : ℚ) : ℤ := if a < 0 then -1 else if 0 < a then 1 else 0

def ratV (x : ℚ) (ps : List ℚ[X]) := variations 0 (ps.map (fun p => ratSign (p.eval x)))

theorem ratV_eq (x : ℚ) (ps : List ℚ[X]) :
    ratV x ps = V (embed x) (ps.map (Polynomial.map embed)) := by
  unfold ratV V
  rw [List.map_map]
  congr 2
  funext p
  simp only [Function.comp_apply,value,eval_map,eval₂_at_apply]
  simp [sign,ratSign,embed]

def lower (h : ℕ) : ℚ := -(2^h+2)

def center (h : ℕ) (q : ℤ) : ℚ := q / 2^(h+3)

def oracle (l : List ℤ) (h : ℕ) (q : ℤ) :=
  let ps := sequence (coeffPoly l)
  ratV (lower h) ps - ratV (center h q) ps

def rank (l : List ℤ) (x : ℝ) := before ((coeffPoly l).map embed).roots.toFinset x

theorem count_distinct {l : List ℤ} {h : ℕ} (hh : height h l)
    (hn : ∃ a ∈ l, a ≠ 0) (q : ℤ) :
    oracle l h q = rank l (embed (center h q)) := by
  have hp := coeffPoly_ne hn
  have hm := (Polynomial.map_ne_zero_iff embed.injective).2 hp
  have base : rank l (embed (lower h)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hm,IsRoot,coeffPoly_eval] at hx
    have he := (abs_le.mp (root_size ⟨hh,hn,hx⟩)).1
    exact if_neg (by simp [lower,embed];linarith)
  dsimp only [oracle]
  rw [ratV_eq,ratV_eq]
  have total := whole_sequence embed hp (embed (lower h)) (embed (center h q))
  unfold rank at *
  dsimp only at total
  omega

theorem rank_correct {l : List ℤ} {h : ℕ} {x : ℝ} (hx : presents h l x) (q : ℤ) :
    oracle l h q < rank l x ↔ (q:ℝ) < 2^(h+3)*x := by
  rw [count_distinct hx.1 hx.2.1]
  have hp := (Polynomial.map_ne_zero_iff embed.injective).2 (coeffPoly_ne hx.2.1)
  have hm : x ∈ ((coeffPoly l).map embed).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot,coeffPoly_eval]
    exact hx.2.2
  unfold rank
  rw [before_rank hm]
  simp only [embed,center,Rat.coe_castHom,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat]
  rw [div_lt_iff₀ (by positivity),mul_comm]

/-- Selection at a specified rank. No correctness hypothesis about
counting, multiplicity, conditioning or absence of zero factors. -/
theorem kth_exact {l : List ℤ} {h : ℕ} {x : ℝ} (hx : presents h l x) :
    let r := isolate (oracle l h) (rank l x) h
    r.2.length = 2*h+5 ∧ |(r.1:ℝ) - 2^(h+3)*x| ≤ 1 ∧
    (classify r.1 = 1 ↔ 0 < x) ∧ (classify r.1 = -1 ↔ x < 0) ∧
    (classify r.1 = 0 ↔ x = 0) :=
  ⟨(isolation_budget _ _ _).1,isolation_error hx (rank_correct hx),
    isolated_sign hx (rank_correct hx)⟩


/-! ## Conversion to integer probes

Each signed remainder is represented on the dyadic grid by a positive
multiple of its value. Multiplying denominators preserves zero and sign.
The formulas need no divisions and are evaluated by BitCost.run.
The following predicate is an algebraic identity for an individual
remainder, independent of any rank, root, variation, or sign decision. -/

variable {ι : Type}

def represents (x : ι → ℤ) (h : ℕ) (f : Formula (Option ι)) (p : ℚ[X]) :=
  ∃ d : ℚ, 0 < d ∧ ∀ q : ℤ,
    (run (fun i : Option ι => i.elim q x) f : ℚ) = d * p.eval (center h q)

theorem rep_const (x : ι → ℤ) (h : ℕ) (a : ℚ) :
    ∃ f, represents x h f (C a) := by
  obtain ⟨f,hf⟩ := const_formula (Option ι) a.num
  refine ⟨f,a.den,by exact_mod_cast a.den_pos,fun q => ?_⟩
  rw [hf,eval_C,mul_comm]
  exact (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp (Rat.num_div_den a)


theorem rep_mul {x : ι → ℤ} {h : ℕ} {p r : ℚ[X]}
    (hp : ∃ f, represents x h f p) (hr : ∃ f, represents x h f r) :
    ∃ f, represents x h f (p*r) := by
  obtain ⟨f,d,hd,hf⟩ := hp
  obtain ⟨g,e,he,hg⟩ := hr
  refine ⟨.times f g,d*e,mul_pos hd he,fun q => ?_⟩
  rw [run,Int.cast_mul,hf,hg,eval_mul];ring

/-- Coefficients of the rational polynomial can alternatively be
provided as pairs of input variables. This existence construction uses
integer constants, so its size is not a uniform bound in the heights. -/
theorem represents_all (x : ι → ℤ) (h : ℕ) (p : ℚ[X]) :
    ∃ f, represents x h f p := by
  induction p using Polynomial.induction_on with
  | C a => exact rep_const x h a
  | add p r hp hr =>
    obtain ⟨f,d,hd,hf⟩ := hp
    obtain ⟨g,e,he,hg⟩ := hr
    obtain ⟨u,hu⟩ := const_formula (Option ι) (e.num * d.den)
    obtain ⟨v,hv⟩ := const_formula (Option ι) (d.num * e.den)
    have hn (a : ℚ) : (a.num:ℚ) = a * a.den :=
      (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ) ≠ 0)).mp (Rat.num_div_den a)
    refine ⟨.plus (.times u f) (.times v g),d*e*d.den*e.den,by positivity,fun q => ?_⟩
    rw [run,run,run,hu,hv,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      hf,hg,eval_add]
    push_cast
    rw [hn e,hn d]
    ring
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    refine rep_mul ih ⟨.var none,2^(h+3),by positivity,fun q => ?_⟩
    rw [eval_X,center,run]
    simp;field_simp

theorem sign_run {x : ι → ℤ} {h : ℕ} {p : ℚ[X]} {f : Formula (Option ι)}
    (hf : represents x h f p) (q : ℤ) :
    sign (run (fun i : Option ι => i.elim q x) f : ℝ) = ratSign (p.eval (center h q)) := by
  obtain ⟨d,hd,he⟩ := hf
  have hu (a : ℤ) : sign (a:ℝ) = ratSign (a:ℚ) := by simp [sign,ratSign]
  rw [hu,he]
  simp [ratSign,mul_neg_iff,mul_pos_iff_of_pos_left hd,hd,not_lt_of_ge hd.le]

theorem normalize_variations (a : ℤ) (l : List ℤ) :
    variations (sign a) (l.map (fun z : ℤ => sign z)) = variations a l := by
  have hn (z : ℤ) : sign z < 0 ↔ z < 0 := by
    unfold sign
    simp only [Int.cast_lt_zero,Int.cast_pos]
    split_ifs <;> omega
  have hp (z : ℤ) : 0 < sign z ↔ 0 < z := by
    unfold sign
    simp only [Int.cast_lt_zero,Int.cast_pos]
    split_ifs <;> omega
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons,variations,sign_zero,Int.cast_eq_zero,hn,hp,ih]

theorem variation_identity {x : ι → ℤ} {h : ℕ}
    {fs : List (Formula (Option ι))} {ps : List ℚ[X]}
    (hf : List.Forall₂ (represents x h) fs ps) (q : ℤ) :
    variations 0 (fs.map (run (fun i => i.elim q x))) = ratV (center h q) ps := by
  let u : Option ι → ℤ := fun i => i.elim q x
  have aux : (fs.map (run u)).map (fun z : ℤ => sign z) =
      ps.map (fun p => ratSign (p.eval (center h q))) := by
    induction hf with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons,ih]
      congr 1;exact sign_run h q
  rw [← normalize_variations 0,show sign (0:ℤ) = 0 by simp [sign],aux]
  rfl

/-- This is the bridge to the predetermined cost model. The only
requirements on the integer probes are coefficient identities, and
the initial variation is evaluated at an explicit finite endpoint. -/
def sturmJob (x : ι → ℤ) (v : ℕ) (fs : List (Formula ι))
    (rows : List (Formula (Option ι))) : Job ι :=
  ⟨fs,rows,ratV (lower (weight fs*v)) (sequence (coeffPoly (fs.map (run x))))⟩

theorem job_certified {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    {fs : List (Formula ι)} {rows : List (Formula (Option ι))}
    (hf : List.Forall₂ (represents x (weight fs*v)) rows
      (sequence (coeffPoly (fs.map (run x)))))
    (hn : ∃ a ∈ fs.map (run x), a ≠ 0) {y : ℝ} (hy : horner y (fs.map (run x)) = 0) :
    certified (sturmJob x v fs rows) x (rank (fs.map (run x)) y) v y := by
  have pres : presents (weight fs*v) (fs.map (run x)) y :=
    ⟨(book_bound hv hx (tariff:=id) monotone_id fs).2.1,hn,hy⟩
  refine ⟨hn,hy,fun q => ?_⟩
  simp only [rootCount,sturmJob,variation_identity hf q]
  exact rank_correct pres q

theorem compile_remainders (x : ι → ℤ) (h : ℕ) (ps : List ℚ[X]) :
    ∃ rows, List.Forall₂ (represents x h) rows ps := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    obtain ⟨f,hf⟩ := represents_all x h p
    obtain ⟨rows,hr⟩ := ih
    exact ⟨f::rows,.cons hf hr⟩

theorem execute_all {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    (fs : List (Formula ι)) (hn : ∃ a ∈ fs.map (run x), a ≠ 0) :
    ∃ rows, rows.length ≤ (coeffPoly (fs.map (run x))).natDegree + 2 ∧
    ∀ y : ℝ, horner y (fs.map (run x)) = 0 →
      let j := sturmJob x v fs rows
      let m := (trace j x (rank (fs.map (run x)) y) v).1
      |(m:ℝ)-2^(weight fs*v+3)*y| ≤ 1 ∧
      (classify m = 1 ↔ 0 < y) ∧ (classify m = -1 ↔ y < 0) ∧
      (classify m = 0 ↔ y = 0) := by
  obtain ⟨rows,hr⟩ := compile_remainders x (weight fs*v)
    (sequence (coeffPoly (fs.map (run x))))
  refine ⟨rows,hr.length_eq.le.trans (sequence_length embed (coeffPoly_ne hn)),?_⟩
  intro y hy
  exact execute hv hx (job_certified hv hx hr hn hy)


/-! ## Uniform probe shapes for a fixed degree

An alternative to expanding every input constant into additions of one.
Each remainder coefficient is supplied by two input wires, numerator
and positive denominator. The resulting formula depends only on the
wire layout, the degree bound and the weight of the defining book.
The cost of producing these coefficient wires is separate. -/

abbrev Row (ι : Type) := List (ι × ι)

def poly (x : ι → ℤ) : Row ι → ℚ[X]
  | [] => 0
  | (a,b)::l => C ((x a:ℚ)/(x b:ℚ)) + X * poly x l

def valid (x : ι → ℤ) (l : Row ι) := ∀ ab ∈ l, 0 < x ab.2

def powerGrid (s : ι) (w : ℕ) : Formula (Option ι) :=
  .times (fpower (.var (some s)) w) (fpower (.plus .unit .unit) 3)

def fixedArg (x : ι → ℤ) (q : ℤ) (i : Option ι) := i.elim q x

theorem powerGrid_run {x : ι → ℤ} {v : ℕ} {s : ι} (hs : x s = 2^v)
    (w : ℕ) (q : ℤ) :
    run (fixedArg x q) (powerGrid s w) = 2^(w*v+3) := by
  simp only [powerGrid,run,fpower_run,fixedArg,Option.elim,hs]
  rw [← pow_mul,mul_comm v,pow_add];norm_num

def probePair (s : ι) (w : ℕ) : Row ι → Formula (Option ι) × Formula (Option ι)
  | [] => (.plus .unit (.neg .unit),.unit)
  | (a,b)::l =>
    let (n,d) := probePair s w l
    let u := Formula.times d (powerGrid s w)
    (.plus (.times (.var (some a)) u) (.times (.times (.var none) n) (.var (some b))),
      .times (.var (some b)) u)

theorem pair_spec {x : ι → ℤ} {v : ℕ} {s : ι} (hs : x s = 2^v)
    (w : ℕ) (l : Row ι) (hv : valid x l) :
    ∃ d : ℚ, 0 < d ∧ ∀ q : ℤ,
      (run (fixedArg x q) (probePair s w l).2 : ℚ) = d ∧
      (run (fixedArg x q) (probePair s w l).1 : ℚ) = d * (poly x l).eval (center (w*v) q) := by
  induction l with
  | nil => exact ⟨1,by norm_num,by simp [poly,probePair,run]⟩
  | cons ab l ih =>
    rcases ab with ⟨a,b⟩
    obtain ⟨d,hd,h⟩ := ih (fun i hi => hv i (List.mem_cons_of_mem _ hi))
    have hb : 0 < (x b:ℚ) := by exact_mod_cast (show 0 < x b from hv (a,b) (.head _))
    refine ⟨x b * (d * 2^(w*v+3)),by positivity,fun q => ?_⟩
    obtain ⟨hD,hN⟩ := h q
    simp only [probePair,run,powerGrid_run hs,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat,hD,hN,poly,eval_add,eval_C,eval_mul,eval_X]
    simp only [fixedArg,Option.elim,center]
    constructor
    · trivial
    · field_simp;ring

def layout (vwire : ι) (w : ℕ) (ls : List (Row ι)) :=
  ls.map (fun r => (probePair vwire w r).1)

theorem layout_correct {x : ι → ℤ} {v : ℕ} {s : ι} (hs : x s = 2^v)
    (w : ℕ) (ls : List (Row ι)) (hv : ∀ l ∈ ls, valid x l) :
    List.Forall₂ (represents x (w*v)) (layout s w ls) (ls.map (poly x)) := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih =>
    obtain ⟨d,hd,h⟩ := pair_spec hs w l (hv l (.head _))
    exact .cons ⟨d,hd,fun q => (h q).2⟩ (ih (fun r hr => hv r (List.mem_cons_of_mem _ hr)))

/-- Includes the actual elementary query charges. Both formula lists
are fixed independently of the target and precision. A row identity
here is a polynomial equality over the rationals, not a rank hypothesis. -/
theorem bounded_sturm {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    {s : ι} (hs : x s = 2^v) (fs : List (Formula ι)) (ls : List (Row ι))
    (hl : ∀ l ∈ ls, valid x l)
    (he : ls.map (poly x) = sequence (coeffPoly (fs.map (run x))))
    (hn : ∃ a ∈ fs.map (run x), a ≠ 0)
    {y : ℝ} (hy : horner y (fs.map (run x)) = 0) (A : ℕ) :
    let rows := layout s (weight fs) ls
    let j := sturmJob x v fs rows
    let k := rank (fs.map (run x)) y
    let m := (trace j x k v).1
    |(m:ℝ)-2^(weight fs*v+3)*y| ≤ 1 ∧
    (classify m = 1 ↔ 0 < y) ∧ (classify m = -1 ↔ y < 0) ∧
    (classify m = 0 ↔ y = 0) ∧ slowBill A j x k v ≤ slowSize A ⟨fs,rows,0⟩ * v^3 := by
  have hr := layout_correct hs (weight fs) ls hl
  rw [he] at hr
  obtain ⟨err,pos,neg,zero⟩ := execute hv hx (job_certified hv hx hr hn hy)
  exact ⟨err,pos,neg,zero,slow_bound A _ _ _ hv⟩


/-! ## Enumerating every rank with no real-number input to the search

The upper endpoint lies beyond the ordinary root bound. All indices
below are obtained by a rational variation count at that endpoint. -/

def totalRoots (l : List ℤ) (h : ℕ) := oracle l h (2^(2*h+4))

theorem total_correct {l : List ℤ} {h : ℕ} (hh : height h l)
    (hn : ∃ a ∈ l, a ≠ 0) :
    totalRoots l h = ((coeffPoly l).map embed).roots.toFinset.card := by
  let r := ((coeffPoly l).map embed).roots.toFinset
  have hm := (Polynomial.map_ne_zero_iff embed.injective).2 (coeffPoly_ne hn)
  have he : embed (center h (2^(2*h+4))) = 2^(h+1) := by
    simp only [embed,center,Rat.coe_castHom,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_ofNat,Int.cast_pow,Int.cast_ofNat]
    rw [div_eq_iff (by positivity),← pow_add,show h+1+(h+3) = 2*h+4 by omega]
  rw [totalRoots,count_distinct hh hn,he]
  have hu (x : ℝ) (hx : x ∈ r) : x ≤ 2^(h+1) := by
    rw [show r = _ from rfl,Multiset.mem_toFinset,mem_roots hm,IsRoot,coeffPoly_eval] at hx
    have hb := (abs_le.mp (root_size ⟨hh,hn,hx⟩)).2
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h)]
  exact (Finset.sum_congr (s₁:=r) rfl
    (fun x hx => if_pos (hu x hx))).trans (by simp [r])

theorem degree_bound (l : List ℤ) : (coeffPoly l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [coeffPoly]
  | cons a l ih =>
    rw [coeffPoly,List.length_cons]
    refine natDegree_add_le _ _ |>.trans (max_le (by simp) ?_)
    exact (natDegree_mul_le.trans (by rw [natDegree_X];omega))

theorem rank_bounds (s : Finset ℝ) {x : ℝ} (hx : x ∈ s) :
    1 ≤ before s x ∧ before s x ≤ s.card := by
  unfold before
  constructor
  · have h := Finset.single_le_sum (s:=s)
      (f:=fun z => if z ≤ x then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) hx
    simpa using h
  · exact (Finset.sum_le_sum (s:=s) (g:=fun _ => (1:ℕ))
      (fun _ _ => by split <;> simp)).trans (by simp)

theorem rank_inj (s : Finset ℝ) : Set.InjOn (fun x => before s x - 1) s := by
  intro x hx y hy h
  have h1 := rank_bounds s hx
  have h2 := rank_bounds s hy
  change before s x - 1 = before s y - 1 at h
  rcases lt_trichotomy x y with hl|he|hr
  · have := (before_rank hy).2 hl;omega
  · exact he
  · have := (before_rank hx).2 hr;omega

theorem rank_cover (s : Finset ℝ) :
    s.image (fun x => before s x - 1) = Finset.range s.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := rank_bounds s hx;omega)
  · rw [Finset.card_image_iff.mpr (rank_inj s),Finset.card_range]

theorem enumerate {l : List ℤ} {h : ℕ} (hh : height h l) (hn : ∃ a ∈ l, a ≠ 0) :
    totalRoots l h ≤ l.length ∧
    ∀ k < totalRoots l h, ∃! x : ℝ, horner x l = 0 ∧ rank l x = k+1 := by
  rw [total_correct hh hn]
  refine ⟨(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le.trans (degree_bound l))),?_⟩
  intro k hk
  let s := ((coeffPoly l).map embed).roots.toFinset
  have hm := (Polynomial.map_ne_zero_iff embed.injective).2 (coeffPoly_ne hn)
  have he (y : ℝ) : y ∈ s ↔ horner y l = 0 := by
    unfold s
    rw [Multiset.mem_toFinset,mem_roots hm,IsRoot,coeffPoly_eval]
  have hi : k ∈ s.image (fun x => before s x - 1) := (rank_cover s).symm ▸
    (Finset.mem_range.mpr hk)
  obtain ⟨x,hx,hk'⟩ := Finset.mem_image.mp hi
  have hb := rank_bounds s hx
  refine ⟨x,⟨(he x).mp hx,show before s x = k+1 by omega⟩,?_⟩
  intro y hy
  change horner y l = 0 ∧ before s y = k+1 at hy
  exact rank_inj s ((he y).mpr hy.1) hx (show before s y-1 = before s x-1 by omega)

theorem search_spec {l : List ℤ} {h : ℕ} (hh : height h l)
    (hn : ∃ a ∈ l, a ≠ 0) {k : ℕ} (hk : k < totalRoots l h) :
    let r := isolate (oracle l h) (k+1) h
    ∃ x : ℝ, horner x l = 0 ∧ rank l x = k+1 ∧ r.2.length = 2*h+5 ∧
      |(r.1:ℝ) - 2^(h+3)*x| ≤ 1 ∧
      (classify r.1 = 1 ↔ 0 < x) ∧ (classify r.1 = -1 ↔ x < 0) ∧
      (classify r.1 = 0 ↔ x = 0) := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := (enumerate hh hn).2 k hk
  have hspec := kth_exact (x:=x) ⟨hh,hn,hx⟩
  rw [hr] at hspec
  exact ⟨x,hx,hr,hspec⟩


/-- The initial variation and upper rank can both be read by the same
integer probe list. No endpoint is supplied as an external certificate. -/
def leftQuery (h : ℕ) : ℤ := -(2^h+2)*2^(h+3)

theorem left_eval (h : ℕ) : center h (leftQuery h) = lower h := by
  unfold center leftQuery lower
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

def integerJob (x : ι → ℤ) (v : ℕ) (fs : List (Formula ι))
    (rows : List (Formula (Option ι))) : Job ι :=
  ⟨fs,rows,variations 0 (rows.map (run (fixedArg x (leftQuery (weight fs*v)))))⟩

theorem integer_job_count {x : ι → ℤ} {v : ℕ} {fs : List (Formula ι)}
    {rows : List (Formula (Option ι))}
    (hr : List.Forall₂ (represents x (weight fs*v)) rows
      (sequence (coeffPoly (fs.map (run x))))) :
    rootCount (integerJob x v fs rows) x = oracle (fs.map (run x)) (weight fs*v) := by
  funext q
  simp only [rootCount,integerJob,fixedArg,variation_identity hr,oracle,left_eval]
  congr 1
  simpa only [left_eval] using variation_identity hr (leftQuery (weight fs*v))

/-- All queries, including initial endpoint comparisons, are reduced
to integer programs. The statement is uniform across repeated roots. -/
theorem search_integers {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    {s : ι} (hs : x s = 2^v) (fs : List (Formula ι)) (ls : List (Row ι))
    (hl : ∀ l ∈ ls, valid x l)
    (he : ls.map (poly x) = sequence (coeffPoly (fs.map (run x))))
    (hn : ∃ a ∈ fs.map (run x), a ≠ 0) :
    let rows := layout s (weight fs) ls
    let j := integerJob x v fs rows
    let h := weight fs * v
    let n := rootCount j x (2^(2*h+4))
    n ≤ fs.length ∧ ∀ k < n, ∃ y : ℝ,
      horner y (fs.map (run x)) = 0 ∧ rank (fs.map (run x)) y = k+1 ∧
      let m := (trace j x (k+1) v).1
      |(m:ℝ)-2^(h+3)*y| ≤ 1 ∧
      (classify m = 1 ↔ 0 < y) ∧ (classify m = -1 ↔ y < 0) ∧
      (classify m = 0 ↔ y = 0) := by
  have hr := layout_correct hs (weight fs) ls hl
  rw [he] at hr
  have hh := (book_bound hv hx (tariff:=id) monotone_id fs).2.1
  dsimp only [trace]
  rw [integer_job_count hr]
  refine ⟨(enumerate hh hn).1.trans (by simp),?_⟩
  intro k hk
  obtain ⟨y,hy,hk',_,h⟩ := search_spec hh hn hk
  exact ⟨y,hy,hk',h⟩

end
end SU8.Count

