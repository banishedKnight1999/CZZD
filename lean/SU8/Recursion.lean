import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Data.Nat.Log

namespace SU8.Recursion

/-- A center supplies its own sign for free and two neighboring signs per coupling. -/
abbrev Visit := Nat × List Nat
abbrev Route := List Visit

def addresses (r : Route) := r.flatMap fun x => x.1 :: x.2
def calls (r : Route) := r.length + (r.map fun x => x.2.length / 2).sum

def neighbor (m a b : Nat) : Bool :=
  (List.range m).any fun j => b == a ^^^ (2^j)

def stepOK (m a b : Nat) : Bool :=
  neighbor m a b || (List.range m).any fun i =>
    (List.range m).any fun j => i != j && b == (a ^^^ (2^i)) ^^^ (2^j)

/-- A return to zero undoes the flips of the target qubit. -/
def legal (m : Nat) (r : Route) : Bool :=
  (r.map Prod.fst).head? == some 0 &&
  r.all (fun x => x.2.length % 2 == 0 && x.2.all (neighbor m x.1)) &&
  (r.zip (r.tail ++ [(0,[])])).all (fun p => stepOK m p.1.1 p.2.1)

def closedCost (m : Nat) :=
  if m = 3 then 6 else if m = 4 then 11 else if m = 5 then 20 else
  if m = 6 then 39 else if m < 15 then 76 * 2^(m-7)
  else 2^(m-1) + 2^m / 2^(Nat.log 2 (m+1))

private theorem address_perm (m : Nat) (r : Route)
    (h : (∀ a ∈ addresses r, a ∈ List.range (2^m)) ∧
      (∀ a ∈ List.range (2^m), (addresses r).count a = (List.range (2^m)).count a)) :
    (addresses r).Perm (List.range (2^m)) := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h' : a ∈ List.range (2^m)
  · exact h.2 a h'
  · rw [List.count_eq_zero_of_not_mem h',
      List.count_eq_zero_of_not_mem (fun ha => h' (h.1 a ha))]

def route3 : Route :=
  [(0, [1, 2]),
   (4, []),
   (7, [5, 6]),
   (3, [])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem route3_checked :
    legal 3 route3 = true ∧ (addresses route3).Perm (List.range (2^3)) ∧
    calls route3 = closedCost 3 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

def route4 : Route :=
  [(0, [4, 8]),
   (1, [5, 9]),
   (2, [6, 10]),
   (3, [7, 11]),
   (15, [13, 14]),
   (12, [])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem route4_checked :
    legal 4 route4 = true ∧ (addresses route4).Perm (List.range (2^4)) ∧
    calls route4 = closedCost 4 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

def route5 : Route :=
  [(0, [1, 2, 4, 8]),
   (17, [16, 19, 21, 25]),
   (23, [22, 31]),
   (7, [3, 5, 6, 15]),
   (13, [9, 12]),
   (28, [20, 29]),
   (26, [18, 24, 27, 30]),
   (10, [11, 14])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem route5_checked :
    legal 5 route5 = true ∧ (addresses route5).Perm (List.range (2^5)) ∧
    calls route5 = closedCost 5 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

def route6 : Route :=
  [(0, [2, 4, 8, 16]),
   (1, [3, 5, 9, 17]),
   (19, [27, 51]),
   (22, [18, 20]),
   (55, [23, 39, 54, 63]),
   (53, [37, 49, 52, 61]),
   (29, [13, 21, 25, 28]),
   (15, [7, 11, 31, 47]),
   (14, [6, 10, 30, 46]),
   (44, [12, 36]),
   (41, [33, 40, 43, 45]),
   (56, [24, 48, 57, 60]),
   (58, [26, 50, 59, 62]),
   (34, [32, 35, 38, 42])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem route6_checked :
    legal 6 route6 = true ∧ (addresses route6).Perm (List.range (2^6)) ∧
    calls route6 = closedCost 6 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩

def route7 : Route :=
  [(0, [1, 2, 4, 8, 16, 32]),
   (33, [37, 41, 49, 97]),
   (35, [3, 34, 39, 43, 51, 99]),
   (47, [45, 46]),
   (127, [63, 95, 111, 119, 125, 126]),
   (123, [59, 91, 107, 121]),
   (114, [50, 98, 112, 115, 118, 122]),
   (80, [64, 82, 84, 88]),
   (81, [17, 65, 83, 85, 89, 113]),
   (73, [75, 77]),
   (13, [5, 9, 12, 15]),
   (29, [21, 25, 28, 31, 61, 93]),
   (23, [7, 19]),
   (54, [22, 38, 55, 62]),
   (52, [20, 36, 48, 53, 60, 116]),
   (56, [57, 58]),
   (104, [40, 72, 96, 105, 106, 120]),
   (108, [44, 76, 110, 124]),
   (101, [100, 103, 109, 117]),
   (71, [67, 69, 79, 87]),
   (70, [6, 66, 68, 78, 86, 102]),
   (94, [90, 92]),
   (26, [18, 24, 27, 30]),
   (10, [11, 14, 42, 74])]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem route7_checked :
    legal 7 route7 = true ∧ (addresses route7).Perm (List.range (2^7)) ∧
    calls route7 = closedCost 7 := by
  exact ⟨by decide +kernel, address_perm _ _ (by decide +kernel), by decide +kernel⟩


theorem closedCost_bound (m : Nat) (hm : 5 ≤ m) :
    8 * closedCost m ≤ 5 * 2^m := by
  by_cases a : m = 5
  · subst m; decide +kernel
  by_cases b : m = 6
  · subst m; decide +kernel
  have hm' : 7 ≤ m := by omega
  simp only [closedCost, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 4 by omega),
    if_neg a, if_neg b]
  split
  · have h : 2^m = 2^(m-7) * 128 := by
      rw [← show (2:Nat)^7 = 128 by decide, ← Nat.pow_add, Nat.sub_add_cancel hm']
    omega
  · have hlog : 4 ≤ Nat.log 2 (m+1) := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    have hd : 16 ≤ 2^(Nat.log 2 (m+1)) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hlog
    have hdiv := Nat.div_le_div_left (a:=2^m) hd (by decide)
    have h : 2^m = 2^(m-1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega

/-- Tree cost before the final scalar correction. -/
def treeCost : Nat → Nat
  | 0 => 0
  | b+1 => if b < 3 then 8 else
      4 * treeCost b + 3 * closedCost b - (if b ≤ 5 then 2 else 0)

def phaseCost (n : Nat) :=
  if 9 ≤ n then 4 * ((n*(n-1)+3) / 4) else 0

def layers (n : Nat) := treeCost n + phaseCost n

theorem first_costs :
    layers 3 = 8 ∧ layers 4 = 48 ∧ layers 5 = 223 ∧ layers 6 = 950 ∧
    layers 7 = 3917 ∧ layers 8 = 15896 ∧ layers 9 = 64112 := by decide +kernel

private theorem phase_step (n : Nat) (h : 9 ≤ n) :
    phaseCost (n+1) ≤ 4 * phaseCost n := by
  have h1 : n*(n+1)+3 ≤ 4*(n*(n-1)) := by
    rw [Nat.mul_sub, Nat.mul_one]
    have h2 : n ≤ n*n := by nlinarith
    rw [Nat.mul_sub]
    have : n * (n + 1) + 3 + 4 * n ≤ 4 * (n * n) := by nlinarith
    omega
  simp only [phaseCost, if_pos h, if_pos (show 9 ≤ n+1 by omega), Nat.add_sub_cancel]
  rw [Nat.mul_comm (n+1) n]
  omega

theorem layers_upper (n : Nat) (hn : 3 ≤ n) : layers n ≤ 4^(n-1) - 2^n := by
  suffices layers n + 2^n ≤ 4^(n-1) by omega
  by_cases a : n < 9
  · have h : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases h with h|h|h|h|h|h <;> subst n <;> decide +kernel
  have hn' : 9 ≤ n := by omega
  clear hn a
  induction n, hn' using Nat.le_induction with
  | base => decide +kernel
  | succ n h ih =>
    have hc := closedCost_bound n (by omega)
    have hp := phase_step n h
    have h4 : 4^n = 4^(n-1)*4 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    unfold layers at *
    rw [treeCost, if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n ≤ 5 by omega),
        Nat.pow_succ, Nat.add_sub_cancel]
    omega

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

/-- Leaf and rotation counts at depth k. -/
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

/-- Recover the angle on each binary branch. -/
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

/-- Rounding errors add along a branch. -/
theorem branch_error {m : Nat} (f b : Bits m → ℝ) (x : Bits m) :
    |(∑ a, b a * chi a x) - f x| ≤ ∑ a, |b a - coefficient f a| := by
  conv_lhs => rw [← walsh_inversion f x]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← sub_mul, abs_mul, chi_abs, mul_one]

theorem dimension_thresholds (m : Nat) :
    (63 ≤ 9 + 5*m ↔ 11 ≤ m) ∧ (63 ≤ 9 + 4*m ↔ 14 ≤ m) := by omega

/-- Fidelity after one global depolarization with contraction c. -/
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

/-- The squared distance between the two unit vectors is 2 - 2*u. -/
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

/-- Insert the trace estimate into the Haar average. -/
theorem baseline_upper (c tr f : ℝ) (m : Nat)
    (htrace : tr ≤ 4 + 60*c^m) (hhaar : f = (8+tr)/72) :
    f ≤ baselineUpper c m := by
  unfold baselineUpper
  linarith

/-- A lower bound on the minimum exceeding the other average separates both. -/
theorem separation (nativeMin nativeAv baseMin baseAv l h : ℝ)
    (hn : l ≤ nativeMin) (hb : baseAv ≤ h) (hstrict : h < l)
    (hmin : nativeMin ≤ nativeAv) (hmax : baseMin ≤ baseAv) :
    baseMin < nativeMin ∧ baseAv < nativeAv := by
  constructor <;> linarith

end SU8.Recursion
