import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
  Section 14.  The combinatorics and the resource recurrences.

  A visit (a, xs) uses the central Walsh coefficient at address a and the
  additional coefficients at addresses in xs.  Calling an interaction costs
  one transition between consecutive centers, including closure, and one
  extra call for each nonempty xs.  No matrix synthesis theorem is assumed
  by the combinatorial checks.  The connection between these combinatorial
  resources and gates is a separate mathematical obligation.
-/
namespace SU8.Recursion

abbrev Visit := Nat × List Nat
abbrev Route := List Visit

def addresses (r : Route) : List Nat := r.flatMap fun x => x.1 :: x.2
def extras (r : Route) := r.countP (fun x => !x.2.isEmpty)
def calls (r : Route) := r.length + extras r

/-- A one-bit change in an m-bit word. -/
abbrev neighbor (m a b : Nat) :=
  ∃ j ∈ List.range m, b = a ^^^ (2^j)

/-- A change of one or two distinct bits in an m-bit word. -/
abbrev stepOK (m a b : Nat) :=
  neighbor m a b ∨
  (∃ i ∈ List.range m, ∃ j ∈ List.range m,
    i ≠ j ∧ b = (a ^^^ (2^i)) ^^^ (2^j))

/-- Closed walks start at zero. Pair the last center with zero as well. -/
abbrev legal (m : Nat) (r : Route) :=
  (r.map Prod.fst).head? = some 0 ∧
  (∀ x ∈ r, x.2.length ≤ 2 ∧ ∀ a ∈ x.2, neighbor m x.1 a) ∧
  (∀ p ∈ r.zip (r.tail ++ [(0,[])]), stepOK m p.1.1 p.2.1)

def route3 : Route := [(0,[1,2]),(4,[]),(7,[5,6]),(3,[])]
def route4 : Route :=
  [(0,[]),(1,[5,9]),(2,[6,10]),(3,[7,11]),(15,[13,14]),(12,[8,4])]

/-- The reflected copy for the high bit at m = 5. -/
def route5 : Route := route4 ++ route4.reverse.map
  (fun x => (x.1+16, x.2.map (fun j => j+16)))

theorem address_perm (m : Nat) (r : Route)
    (h : (∀ a ∈ addresses r, a ∈ List.range (2^m)) ∧
      (∀ a ∈ List.range (2^m), (addresses r).count a = (List.range (2^m)).count a)) :
    (addresses r).Perm (List.range (2^m)) := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h' : a ∈ List.range (2^m)
  · exact h.2 a h'
  · rw [List.count_eq_zero_of_not_mem h',
      List.count_eq_zero_of_not_mem (fun ha => h' (h.1 a ha))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem route3_checked :
    legal 3 route3 ∧ (addresses route3).Perm (List.range (2^3)) ∧ calls route3 = 6 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem route4_checked :
    legal 4 route4 ∧ (addresses route4).Perm (List.range (2^4)) ∧ calls route4 = 11 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem route5_checked :
    legal 5 route5 ∧ (addresses route5).Perm (List.range (2^5)) ∧ calls route5 = 22 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

theorem capacity (r : Route) (h : ∀ x ∈ r, x.2.length ≤ 2) :
    (addresses r).length ≤ r.length + 2 * extras r := by
  induction r with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    unfold addresses extras at *
    rw [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_cons, List.countP_cons]
    cases h₂ : x.2 with
    | nil =>
      simp only [List.length_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false]
      omega
    | cons a as' =>
      rw [h₂, List.length_cons] at hx
      simp only [List.length_cons, List.isEmpty_cons, Bool.not_false, if_true]
      omega

/-- The route-model lower bound ceil(2^(m+1)/3), not a lower bound for
    arbitrary implementations of a multiplexed rotation. -/
theorem route_lower (m : Nat) (r : Route) (h : legal m r)
    (hc : (addresses r).Perm (List.range (2^m))) :
    (2^(m+1)+2)/3 ≤ calls r := by
  have cap := capacity r (fun x hx => (h.2.1 x hx).1)
  have cover := hc.length_eq
  rw [List.length_range] at cover
  have ex : extras r ≤ r.length := List.countP_le_length
  rw [Nat.pow_succ]
  unfold calls
  omega

theorem optimal_small_routes :
    (∀ r, legal 3 r → (addresses r).Perm (List.range (2^3)) → calls route3 ≤ calls r) ∧
    (∀ r, legal 4 r → (addresses r).Perm (List.range (2^4)) → calls route4 ≤ calls r) ∧
    (∀ r, legal 5 r → (addresses r).Perm (List.range (2^5)) → calls route5 ≤ calls r) := by
  exact ⟨fun r h c => route_lower 3 r h c, fun r h c => route_lower 4 r h c,
    fun r h c => route_lower 5 r h c⟩

end SU8.Recursion

namespace SU8.Recursion

/-- Formula (14.6), for m ≥ 3. The general Gray-code construction producing
    this cost for all m is not part of this recurrence calculation. -/
def closedCost (m : Nat) := if m = 3 then 6 else 11 * 2^(m-4)

/-- Shifted index k = n - 3. (14.8) reserves one 8-layer word at each leaf. -/
def layers : Nat → Nat
  | 0 => 8
  | k+1 => 4 * layers k + 3 * closedCost (k+3) - 1

theorem closedCost_small :
    closedCost 3 = calls route3 ∧ closedCost 4 = calls route4 ∧
      closedCost 5 = calls route5 := by decide +kernel

theorem layers_scaled (k : Nat) :
    6 * layers (k+1) + 99 * 2^k = 391 * 4^k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [layers, closedCost, if_neg (by omega),
        show k+1+3-4=k by omega, Nat.pow_succ 2 k, Nat.pow_succ 4 k]
    have := Nat.two_pow_pos k
    omega

/-- The stated formula solves the exact recurrence, even at the boundary n=4. -/
theorem layers_exact (n : Nat) (hn : n ≥ 4) :
    layers (n-3) = (391 * 4^(n-4) - 99 * 2^(n-4) + 2) / 6 := by
  have h := layers_scaled (n-4)
  rw [show n-4+1=n-3 by omega] at h
  have := Nat.pow_le_pow_left (show 2 ≤ 4 by decide) (n-4)
  omega

/-- Any resource count bounded above by the prescribed recurrence is bounded by
    (14.1). This does not assume the count actually meets the bound. -/
theorem layers_upper (T : Nat → Nat) (hbase : T 3 ≤ 8)
    (hstep : ∀ m, 3 ≤ m → T (m+1) ≤ 4 * T m + 3 * closedCost m - 1)
    (n : Nat) (hn : n ≥ 4) :
    T n ≤ (391 * 4^(n-4) - 99 * 2^(n-4) + 2) / 6 := by
  have h : ∀ k, T (k+3) ≤ layers k := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      rw [layers, show k+1+3=k+3+1 by omega]
      have ht := hstep (k+3) (by omega)
      omega
  rw [← layers_exact n hn]
  simpa only [show n-3+3=n by omega] using h (n-3)

theorem first_costs :
    layers 0 = 8 ∧ layers 1 = 49 ∧ layers 2 = 228 ∧ layers 3 = 977 ∧
    layers 4 = 4039 := by decide +kernel

/-- Reference count for three ordinary cyclic Gray traversals at every node. -/
def plain : Nat → Nat
  | 0 => 8
  | k+1 => 4 * plain k + 3 * 2^(k+3)

theorem plain_exact (k : Nat) : plain k = 20 * 4^k - 12 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [plain, ih, Nat.pow_add, Nat.pow_succ 4 k, Nat.pow_succ 2 k]
    have := Nat.pow_le_pow_left (show 2 ≤ 4 by decide) k
    omega

/-- Formula (14.9) and the multiplicity of multiplexed rotations. -/
def leaves : Nat → Nat
  | 0 => 1
  | k+1 => 4 * leaves k

def walsh : Nat → Nat
  | 0 => 0
  | k+1 => 4 * walsh k + 3 * 2^(k+3)

def multiplexed : Nat → Nat
  | 0 => 0
  | k+1 => 4 * multiplexed k + 3

theorem leaf_counts (k : Nat) :
    leaves k = 4^k ∧ walsh k = 12 * (4^k - 2^k) ∧
    multiplexed k = 4^k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [leaves, walsh, multiplexed, a, b, c, Nat.pow_add 2 k 3,
        Nat.pow_succ 4 k, Nat.pow_succ 2 k]
    have := Nat.pow_le_pow_left (show 2 ≤ 4 by decide) k
    have := Nat.two_pow_pos k
    omega

/-- Uniform substitution of at most 28 frames at each leaf. -/
theorem replacement_bound (s : List Nat) (k : Nat)
    (hsize : s.length = leaves k) (h : ∀ t ∈ s, t ≤ 28) :
    layers k + 8 * (s.map (fun t => t-1)).sum ≤ layers k + 216 * 4^k := by
  have hcost : ∀ r : List Nat, (∀ t ∈ r, t ≤ 28) →
      (r.map (fun t => t-1)).sum ≤ 27 * r.length := by
    intro r hr
    induction r with
    | nil => decide
    | cons a r ih =>
      have h1 := hr a (by simp)
      have h2 := ih (fun t ht => hr t (by simp [ht]))
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hsum := hcost s h
  rw [hsize, (leaf_counts k).1] at hsum
  omega

end SU8.Recursion

namespace SU8.Recursion

/-- A Walsh character, with one sign for each binary coordinate. -/
abbrev Bits (m : Nat) := Fin m → Bool
def signAt (a x : Bool) : ℝ := if a && x then -1 else 1
def chi {m : Nat} (a x : Bits m) : ℝ := ∏ i, signAt (a i) (x i)

theorem one_coordinate (x y : Bool) :
    ∑ a, signAt a x * signAt a y = if x=y then (2:ℝ) else 0 := by
  rw [Fintype.sum_bool]
  cases x <;> cases y <;> norm_num [signAt]

theorem walsh_orthogonality {m : Nat} (x y : Bits m) :
    ∑ a, chi a x * chi a y = if x=y then (2:ℝ)^m else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (a : Bool) => signAt a (x i) * signAt a (y i))]
  simp_rw [one_coordinate]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp (fun e => h (funext e))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

noncomputable def coefficient {m : Nat} (f : Bits m → ℝ) (a : Bits m) :=
  ((2:ℝ)^m)⁻¹ * ∑ x, chi a x * f x

/-- The inverse formula in (14.2), on every binary branch. -/
theorem walsh_inversion {m : Nat} (f : Bits m → ℝ) (x : Bits m) :
    ∑ a, coefficient f a * chi a x = f x := by
  calc
    _ = ((2:ℝ)^m)⁻¹ * ∑ y, (∑ a, chi a y * chi a x) * f y := by
      unfold coefficient
      simp_rw [mul_assoc, Finset.sum_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = f x := by
      have h : (2:ℝ)^m ≠ 0 := (pow_pos (by norm_num : (0:ℝ)<2) m).ne'
      simp_rw [walsh_orthogonality, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
          ← mul_assoc, inv_mul_cancel₀ h, one_mul]

theorem chi_abs {m : Nat} (a x : Bits m) : |chi a x| = 1 := by
  suffices ∀ s : Finset (Fin m), |∏ i ∈ s, signAt (a i) (x i)| = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul, ih, mul_one]
    unfold signAt
    split <;> simp

/-- The pointwise phase estimate preceding (14.10). -/
theorem branch_error {m : Nat} (f b : Bits m → ℝ) (x : Bits m) :
    |(∑ a, b a * chi a x) - f x| ≤ ∑ a, |b a - coefficient f a| := by
  conv_lhs => rw [← walsh_inversion f x]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← sub_mul, abs_mul, chi_abs, mul_one]

end SU8.Recursion

namespace SU8.Recursion

/-- Error accounting behind (14.10). The precision rule is expressed by the
    denominator inequality, without making a real-logarithm computation. -/
theorem allocation (p : Nat) (ε base phase : ℝ) (errors : List ℝ)
    (h0 : base ≤ ε / 4) (h1 : phase ≤ ε / 4)
    (he : ∀ e ∈ errors, e ≤ ((2:ℝ)^p)⁻¹)
    (hb : 2 * (errors.length:ℝ) ≤ ε * 2^p) :
    base + phase + errors.sum ≤ ε := by
  have sum : errors.sum ≤ (errors.length:ℝ) * ((2:ℝ)^p)⁻¹ := by
    clear hb
    induction errors with
    | nil => simp
    | cons a l ih =>
      have ha := he a (by simp)
      have ht := ih (fun z hz => he z (by simp [hz]))
      rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have pos := pow_pos (by norm_num : (0:ℝ) < 2) p
  have hl := mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr pos.le)
  rw [mul_assoc ε, mul_inv_cancel₀ pos.ne', mul_one] at hl
  linarith

/-- Numerical capacities for the dimension arguments. These are the dimensions
    permitted by the gauge counts, not rank or surjectivity statements. -/
theorem dimension_thresholds (m : Nat) :
    (63 ≤ 9 + 9*m ↔ 6 ≤ m) ∧ (63 ≤ 9 + 7*m ↔ 8 ≤ m) ∧
    (63 ≤ 9 + 4*m ↔ 14 ≤ m) := by omega

/-- The part of Theorem 16.2 after the channel decomposition. The scalar map
    is the change to fidelity under one global depolarization with contraction c. -/
noncomputable def depol (f c : ℝ) := c * f + (1-c) / 8

theorem depol_sequence (cs : List ℝ) (f : ℝ) :
    cs.foldl depol f = 1/8 + cs.prod * (f-1/8) := by
  induction cs generalizing f with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, List.prod_cons]
    unfold depol
    ring

theorem contraction_lower (cs : List ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ c ∈ cs, b ≤ c) : b ^ cs.length ≤ cs.prod := by
  induction cs with
  | nil => simp
  | cons c l ih =>
    have hc := h c (by simp)
    have hcs := ih (fun d hd => h d (by simp [hd]))
    rw [List.length_cons, List.prod_cons, pow_succ, mul_comm _ b]
    exact mul_le_mul hc hcs (pow_nonneg hb _) (hb.trans hc)

noncomputable def nativeLower (a k ε : ℝ) := 1/8 + a^8 * k^9 * ((1-ε^2/2)^2 - 1/8)
noncomputable def baselineUpper (c : ℝ) (m : Nat) := (12+60*c^m)/72

/-- Given the real part u and imaginary part v of an overlap of unit vectors,
    the equation 2 - 2*u is their squared distance. All bounds here are
    uniform in the input. The passage from quantum channels to this scalar
    model is not an assumption about a measured device. -/
theorem native_lower (a k ε u v : ℝ) (as' ks : List ℝ)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hd : 2 - 2*u ≤ ε^2) (hna : as'.length = 8) (hnk : ks.length = 9)
    (has : ∀ c ∈ as', a ≤ c) (hks : ∀ c ∈ ks, k ≤ c) :
    nativeLower a k ε ≤ (as' ++ ks).foldl depol (u^2 + v^2) := by
  have ha' := contraction_lower as' ha has
  have hk' := contraction_lower ks hk hks
  rw [hna] at ha'
  rw [hnk] at hk'
  have hc := mul_le_mul ha' hk' (pow_nonneg hk 9) ((pow_nonneg ha 8).trans ha')
  have hε2 : ε ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hε hε' 2
  have hlo : (1:ℝ)/2 ≤ 1-ε^2/2 := by linarith
  have hpos : 0 ≤ 1-ε^2/2 := by linarith
  have hav := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hlo 2
  have hreal := pow_le_pow_left₀ hpos (by linarith : 1-ε^2/2 ≤ u) 2
  have hq : (1-ε^2/2)^2 - 1/8 ≤ u^2 + v^2 - 1/8 := by linarith [sq_nonneg v]
  rw [depol_sequence, List.prod_append]
  unfold nativeLower
  exact add_le_add le_rfl (mul_le_mul hc hq (by linarith)
    ((mul_nonneg (pow_nonneg ha _) (pow_nonneg hk _)).trans hc))

/-- The scalar inference from the Haar average formula and (16.5).
    Neither Schatten Hölder nor the channel's spectrum is assumed proved here. -/
theorem baseline_upper (c tr f : ℝ) (m : Nat)
    (htrace : tr ≤ 4 + 60*c^m) (hhaar : f = (8+tr)/72) :
    f ≤ baselineUpper c m := by
  unfold baselineUpper
  linarith

/-- Strict separation for the two summary statistics, given the scalar bounds.
    The two worst targets need not coincide. -/
theorem separation (nativeMin nativeAv baseMin baseAv l h : ℝ)
    (hn : l ≤ nativeMin) (hb : baseAv ≤ h) (hstrict : h < l)
    (hmin : nativeMin ≤ nativeAv) (hmax : baseMin ≤ baseAv) :
    baseMin < nativeMin ∧ baseAv < nativeAv := by
  constructor <;> linarith

/- The stated fidelity comparisons evaluated with exact rational constants. -/
set_option maxHeartbeats 900000 in
theorem example_bounds (ε : ℝ) (hε : 0 ≤ ε) (hs : ε ≤ 1/100000000) :
    baselineUpper (1-4*(1/100)/3) 14 < 85724/100000 ∧
    91495/100000 < nativeLower (1-8*(1/100)/7) (1-8*(1/1000)/7) ε ∧
    (877:ℝ)/1000 < (1-9*(1/100)/8)^8 * (1-3*(1/1000)/2)^27 * (1-ε^2/2)^2 := by
  have he := pow_le_pow_left₀ hε hs 2
  have hu : (1:ℝ) - (1/100000000)^2 / 2 ≤ 1 - ε^2 / 2 := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 - (1/100000000)^2 / 2) hu 2
  refine ⟨by norm_num [baselineUpper], ?_, ?_⟩
  · unfold nativeLower
    generalize (1 - ε ^ 2 / 2)^2 = s at *
    norm_num at hsq ⊢
    linarith
  · generalize (1 - ε ^ 2 / 2)^2 = s at *
    norm_num at hsq ⊢
    linarith

end SU8.Recursion

namespace SU8.Recursion

/- Section 15.2. The local channel estimates (charge b for an active call,
   a convex combination after recording a measurement outcome, no charge for
   an exact reset) are inputs to this part of the verification. Histories are
   chronological lists. The probability law may depend on the entire record. -/

abbrev History := List Bool
abbrev Probability := {p : ℝ // 0 ≤ p ∧ p ≤ 1}

/-- Labels here are measurement indices, starting at zero. A well-formed
    program reads only previously assigned labels. Out-of-range reads are
    totalized by false; the combinatorial inequality holds even then. -/
def xorGuard (h : History) (ids : List Nat) (value : Bool) : Bool :=
  (ids.foldl (fun x i => x ^^ h.getD i false) false) == value

inductive Op
  | call (cost : ℝ) (ids : List Nat) (value : Bool)
  | measure (p : History → Probability)
  | skip

def measurements : List Op → Nat
  | [] => 0
  | .measure _ :: ops => measurements ops + 1
  | _ :: ops => measurements ops

noncomputable def pathCost : List Op → History → History → ℝ
  | [], _, _ => 0
  | .skip :: ops, h, xs => pathCost ops h xs
  | .call b ids v :: ops, h, xs =>
      (if xorGuard h ids v then b else 0) + pathCost ops h xs
  | .measure _ :: ops, h, xs =>
      pathCost ops (h ++ [xs.headD false]) xs.tail

noncomputable def worstCost : List Op → History → ℝ
  | [], _ => 0
  | .skip :: ops, h => worstCost ops h
  | .call b ids v :: ops, h =>
      (if xorGuard h ids v then b else 0) + worstCost ops h
  | .measure _ :: ops, h =>
      max (worstCost ops (h ++ [false])) (worstCost ops (h ++ [true]))

noncomputable def averageCost : List Op → History → ℝ
  | [], _ => 0
  | .skip :: ops, h => averageCost ops h
  | .call b ids v :: ops, h =>
      (if xorGuard h ids v then b else 0) + averageCost ops h
  | .measure p :: ops, h => (1-(p h).val) * averageCost ops (h ++ [false]) +
      (p h).val * averageCost ops (h ++ [true])

theorem path_le_worst (ops : List Op) (h xs : History) :
    pathCost ops h xs ≤ worstCost ops h := by
  induction ops generalizing h xs with
  | nil => exact le_rfl
  | cons o ops ih =>
    cases o with
    | skip => exact ih h xs
    | call b ids v => exact add_le_add le_rfl (ih h xs)
    | measure p =>
      rw [pathCost, worstCost]
      apply (ih _ _).trans
      cases xs.headD false
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- The maximum is attained among all formal outcomes of the right length;
    the maximizing outcomes need not have positive probability. -/
theorem worst_attained (ops : List Op) (h : History) :
    ∃ xs : History, xs.length = measurements ops ∧
      pathCost ops h xs = worstCost ops h := by
  induction ops generalizing h with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons o ops ih =>
    cases o with
    | skip => exact ih h
    | call b ids v =>
      obtain ⟨xs,hx,hv⟩ := ih h
      exact ⟨xs,hx, congrArg (fun z => (if xorGuard h ids v then b else 0) + z) hv⟩
    | measure p =>
      rcases le_total (worstCost ops (h ++ [false])) (worstCost ops (h ++ [true])) with h₁|h₁
      · obtain ⟨xs,hx,hv⟩ := ih (h ++ [true])
        refine ⟨true :: xs, ?_, ?_⟩
        · rw [measurements, List.length_cons, hx]
        · rw [worstCost, max_eq_right h₁]
          exact hv
      · obtain ⟨xs,hx,hv⟩ := ih (h ++ [false])
        refine ⟨false :: xs, ?_, ?_⟩
        · rw [measurements, List.length_cons, hx]
        · rw [worstCost, max_eq_left h₁]
          exact hv

/-- Backwards scalar-budget induction behind (15.4). -/
theorem feedback_bound (ops : List Op) (h : History) :
    averageCost ops h ≤ worstCost ops h := by
  induction ops generalizing h with
  | nil => exact le_rfl
  | cons o ops ih =>
    cases o with
    | skip => exact ih h
    | call b ids v => exact add_le_add le_rfl (ih h)
    | measure p =>
      rw [averageCost, worstCost]
      let m := max (worstCost ops (h ++ [false])) (worstCost ops (h ++ [true]))
      have h₀ : averageCost ops (h ++ [false]) ≤ m := (ih _).trans (le_max_left _ _)
      have h₁ : averageCost ops (h ++ [true]) ≤ m := (ih _).trans (le_max_right _ _)
      have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (p h).property.2)
      have h₃ := mul_le_mul_of_nonneg_left h₁ (p h).property.1
      exact (add_le_add h₂ h₃).trans (le_of_eq (by change _ = m; ring))

end SU8.Recursion
