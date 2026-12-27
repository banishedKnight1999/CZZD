import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Inductions
import SU8.Projection
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Bit-cost lemmas for §§11–12

All costs are binary costs. Integer input data and interval endpoints are
represented explicitly. A count oracle stands for a *certified* cumulative
root count (e.g. a Sturm variation); in particular no floating point
guess is interpreted as a comparison. Numerical rate estimates below
separate the kernel operations from the algorithms that provide them.
-/
namespace SU8.BitCost

/-- Ascending coefficient order. Leading zeroes are allowed. -/
def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a + x * horner x l

def height (h : ℕ) (l : List ℤ) := ∀ a ∈ l, |a| ≤ 2^h
def presents (h : ℕ) (l : List ℤ) (x : ℝ) :=
  height h l ∧ (∃ a ∈ l, a ≠ 0) ∧ horner x l = 0

theorem tiny_tail (x : ℝ) {h : ℕ} (hx : |x| * (2^h + 1) < 1)
    {l : List ℤ} (hh : height h l) : |x * horner x l| < 1 := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    have ha : |(a:ℝ)| ≤ 2^h := by exact_mod_cast hh a (.head _)
    have ht := ih (fun b hb => hh b (.tail _ hb))
    rw [abs_mul, horner]
    apply lt_of_le_of_lt _ hx
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add ha ht.le)) (abs_nonneg _)

/-- §11.1. A nonzero real algebraic number cannot be confused with zero,
even if the annihilator has a power of the variable as a factor. -/
theorem root_gap {x : ℝ} {h : ℕ} {l : List ℤ} (p : presents h l x) (hx : x ≠ 0) :
    1 ≤ |x| * (2^h + 1) := by
  by_contra! ht
  induction l with
  | nil => simp [presents] at p
  | cons a l ih =>
    obtain ⟨hh,ne,hz⟩ := p
    have tail : height h l := fun b hb => hh b (.tail _ hb)
    rw [horner] at hz
    by_cases ha : a = 0
    · subst a
      apply ih
      simp only [Int.cast_zero, zero_add] at hz
      refine ⟨tail, ?_, (mul_eq_zero.mp hz).resolve_left hx⟩
      obtain ⟨b,hb,nb⟩ := ne
      exact ⟨b,(List.mem_cons.mp hb).resolve_left nb,nb⟩
    · have small := tiny_tail x ht tail
      have ah : (1:ℝ) ≤ |(a:ℝ)| := by
        have v : 1 ≤ |a| := by have h0 := abs_pos.mpr ha; omega
        exact_mod_cast v
      have eq : (a:ℝ) = -(x * horner x l) := eq_neg_of_add_eq_zero_left hz
      rw [eq, abs_neg] at ah
      exact (not_lt.mpr ah) small

theorem horner_append (x : ℝ) (l k : List ℤ) :
    horner x (l ++ k) = horner x l + x^l.length * horner x k := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    simp only [List.cons_append, horner, ih, List.length_cons, pow_succ]
    ring

theorem horner_reverse (x : ℝ) (l : List ℤ) :
    x * horner x l.reverse = x^l.length * horner x⁻¹ l := by
  induction l with
  | nil => simp [horner]
  | cons a l ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [List.reverse_cons, horner_append, List.length_reverse, horner, horner,
      List.length_cons, pow_succ, horner, mul_add, ih]
    field_simp
    ring

theorem root_size {x : ℝ} {h : ℕ} {l : List ℤ} (p : presents h l x) :
    |x| ≤ 2^h + 1 := by
  by_cases hx : x = 0
  · simp [hx]; positivity
  have r : presents h l.reverse x⁻¹ := by
    obtain ⟨ha,⟨a,ha',hna⟩,he⟩ := p
    refine ⟨fun b hb => ha b (List.mem_reverse.mp hb), ⟨a,List.mem_reverse.mpr ha',hna⟩,?_⟩
    have t := horner_reverse x⁻¹ l
    rw [inv_inv,he,mul_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (inv_ne_zero hx)
  have hgap := root_gap r (inv_ne_zero hx)
  rw [abs_inv,inv_mul_eq_div] at hgap
  exact (one_le_div (abs_pos.mpr hx)).mp hgap

/-- A unit-width certified integer enclosure gives a ternary decision. -/
def classify (a : ℤ) : ℤ := if 1 < a then 1 else if a < -1 then -1 else 0

theorem exact_decision {x : ℝ} {h : ℕ} {l : List ℤ} (p : presents h l x)
    (m : ℤ) (approx : |(m:ℝ) - 2^(h+3) * x| ≤ 1) :
    (classify m = 1 ↔ 0 < x) ∧ (classify m = -1 ↔ x < 0) ∧
    (classify m = 0 ↔ x = 0) := by
  have gap : x ≠ 0 → 4 ≤ 2^(h+3) * |x| := by
    intro hx
    have h1 : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    have u := mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
    rw [pow_add]
    nlinarith only [u,root_gap p hx]
  have a := abs_le.mp approx
  rcases lt_trichotomy x 0 with hn|hz|hp
  · have u := gap hn.ne
    rw [abs_of_neg hn] at u
    have ml : (m:ℝ) < -1 := by linarith
    have m' : m < -1 := by exact_mod_cast ml
    simp [classify,m',not_lt.mpr (le_trans m'.le (by norm_num : (-1:ℤ) ≤ 1)),hn,hn.ne,not_lt.mpr hn.le]
  · subst x
    simp only [mul_zero,sub_zero] at approx
    have u : |m| ≤ 1 := by exact_mod_cast approx
    have u' : ¬1 < m := not_lt.mpr (abs_le.mp u).2
    have v : ¬m < -1 := not_lt.mpr (abs_le.mp u).1
    simp [classify,u',v]
  · have u := gap hp.ne'
    rw [abs_of_pos hp] at u
    have ml : (1:ℝ) < m := by linarith
    have m' : 1 < m := by exact_mod_cast ml
    simp [classify,m',hp,hp.ne',not_lt.mpr hp.le]

/-- The first k distinct roots are numbered starting at one. A comparison
uses count(q) = # {roots ≤ q / 2^(h+3)}. Thus the k-th root lies strictly
above this dyadic point iff count(q) < k. Exact ties take the left branch. -/
def bisect (count : ℤ → ℕ) (k : ℕ) : ℕ → ℤ → ℤ × List ℤ
  | 0, lo => (lo, [])
  | j+1, lo =>
    let mid := lo + 2^j
    let sub := bisect count k j (if count mid < k then mid else lo)
    (sub.1, mid :: sub.2)

theorem bisect_trace (count : ℤ → ℕ) (k j : ℕ) (lo : ℤ) :
    let r := bisect count k j lo
    r.2.length = j ∧ (∀ q ∈ r.2, lo ≤ q ∧ q ≤ lo+2^j) ∧
    lo ≤ r.1 ∧ r.1 < lo + 2^j := by
  induction j generalizing lo with
  | zero => simp [bisect]
  | succ j ih =>
    let mid := lo + (2:ℤ)^j
    let sub := if count mid < k then mid else lo
    have hl : lo ≤ sub ∧ sub ≤ mid := by
      have hp : (0:ℤ) < 2^j := by positivity
      dsimp [sub,mid]
      split <;> omega
    obtain ⟨t,h,l,u⟩ := ih sub
    change (mid :: (bisect count k j sub).2).length = j+1 ∧
      (∀ q ∈ mid :: (bisect count k j sub).2, lo ≤ q ∧ q ≤ lo+2^(j+1)) ∧
      lo ≤ (bisect count k j sub).1 ∧ (bisect count k j sub).1 < lo+2^(j+1)
    rw [List.length_cons,t,pow_succ]
    refine ⟨rfl, ?_, by omega, by dsimp [mid] at hl; omega⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · dsimp [mid] at *
      omega
    · specialize h q hq
      dsimp [mid] at hl
      omega

theorem bisect_spec {y : ℝ} {count : ℤ → ℕ} {k : ℕ}
    (correct : ∀ q : ℤ, count q < k ↔ (q:ℝ) < y)
    (j : ℕ) (lo : ℤ) (l : lo ≤ y) (u : y ≤ (lo:ℝ)+2^j) :
    let m : ℤ := (bisect count k j lo).1
    (m:ℝ) ≤ y ∧ y ≤ (m:ℝ)+1 := by
  induction j generalizing lo with
  | zero => simpa [bisect] using And.intro l u
  | succ j ih =>
    rw [pow_succ] at u
    let mid := lo + (2:ℤ)^j
    have hm : (mid:ℝ) = lo + (2:ℝ)^j := by simp [mid]
    by_cases h : count mid < k
    · have lt := (correct mid).mp h
      have s := ih mid lt.le (by linarith)
      simpa only [bisect, ← show mid = lo + (2:ℤ)^j from rfl, if_pos h] using s
    · have le := le_of_not_gt (mt (correct mid).mpr h)
      have s := ih lo l (by linarith)
      simpa only [bisect, ← show mid = lo + (2:ℤ)^j from rfl, if_neg h] using s

/-- Executable endpoint of a bounded search; independent of branch spacing. -/
def isolate (count : ℤ → ℕ) (k h : ℕ) :=
  bisect count k (2*h+5) (-(2:ℤ)^(2*h+4))

theorem isolation_budget (count : ℤ → ℕ) (k h : ℕ) :
    let r := isolate count k h
    r.2.length = 2*h+5 ∧ (∀ q ∈ r.2, |q| ≤ 2^(2*h+4)) ∧
    |r.1| ≤ 2^(2*h+4) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bisect_trace count k (2*h+5) (-(2:ℤ)^(2*h+4))
  have span : -(2:ℤ)^(2*h+4)+2^(2*h+5) = 2^(2*h+4) := by
    rw [show 2*h+5 = 2*h+4+1 by omega, pow_succ]; ring
  rw [span] at h₂ h₄
  exact ⟨h₁,fun q hq => abs_le.mpr (h₂ q hq),abs_le.mpr ⟨h₃,h₄.le⟩⟩

theorem isolation_error {x : ℝ} {h : ℕ} {l : List ℤ} (p : presents h l x)
    {count : ℤ → ℕ} {k : ℕ}
    (correct : ∀ q : ℤ, count q < k ↔ (q:ℝ) < 2^(h+3) * x) :
    |((isolate count k h).1:ℝ) - 2^(h+3)*x| ≤ 1 := by
  have scaled : |2^(h+3) * x| ≤ 2^(2*h+4) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(h+3)),
      show 2*h+4 = (h+3)+(h+1) by omega,pow_add _ (h+3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    linarith [root_size p,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h)]
  obtain ⟨l0,r0⟩ := abs_le.mp scaled
  have hr := bisect_spec correct (2*h+5) (-(2:ℤ)^(2*h+4))
    (by push_cast; exact l0)
    (by push_cast;rw [show 2*h+5 = 2*h+4+1 by omega,pow_succ _ (2*h+4)];linarith)
  unfold isolate
  exact abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩

theorem isolated_sign {x : ℝ} {h : ℕ} {l : List ℤ} (p : presents h l x)
    {count : ℤ → ℕ} {k : ℕ}
    (correct : ∀ q : ℤ, count q < k ↔ (q:ℝ) < 2^(h+3) * x) :
    let m := (isolate count k h).1
    (classify m = 1 ↔ 0 < x) ∧ (classify m = -1 ↔ x < 0) ∧
    (classify m = 0 ↔ x = 0) :=
  exact_decision p _ (isolation_error p correct)


/-- A fixed integer straight line program, with fan-out expanded. Rational
pairs can be handled without division by keeping both coordinates. -/
inductive Formula (ι : Type) where
  | var : ι → Formula ι
  | unit : Formula ι
  | neg : Formula ι → Formula ι
  | plus : Formula ι → Formula ι → Formula ι
  | times : Formula ι → Formula ι → Formula ι

variable {ι : Type}

def run (x : ι → ℤ) : Formula ι → ℤ
  | .var i => x i
  | .unit => 1
  | .neg a => -run x a
  | .plus a b => run x a + run x b
  | .times a b => run x a * run x b

def nodes : Formula ι → ℕ
  | .var _ | .unit => 1
  | .neg a => nodes a + 1
  | .plus a b | .times a b => nodes a + nodes b + 1

theorem formula_height {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    (a : Formula ι) : |run x a| ≤ 2^(nodes a * v) := by
  have mono : Monotone fun n : ℕ => (2:ℤ)^(n*v) :=
    fun _ _ h => pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right v h)
  induction a with
  | var i => simpa [run,nodes] using hx i
  | unit => simp only [run,abs_one]; exact one_le_pow₀ (by decide)
  | neg a ih =>
    simp only [run,nodes,abs_neg]
    exact ih.trans (mono (by omega : nodes a ≤ nodes a+1))
  | plus a b ha hb =>
    simp only [run,nodes]
    have sa := ha.trans (mono (by omega : nodes a ≤ nodes a + nodes b))
    have sb := hb.trans (mono (by omega : nodes b ≤ nodes a + nodes b))
    refine (abs_add_le _ _).trans ((add_le_add sa sb).trans ?_)
    rw [← mul_two, ← pow_succ]
    exact pow_le_pow_right₀ (by decide) (by simp only [Nat.add_mul,one_mul];omega)
  | times a b ha hb =>
    simp only [run,nodes,abs_mul]
    refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, ← Nat.add_mul]
    exact mono (by omega : nodes a + nodes b ≤ nodes a + nodes b + 1)

/-- The tariff is for a single signed integer instruction at its operand
and result width. A unit overhead for sign and carry is included. -/
def bill (tariff : ℕ → ℕ) (v : ℕ) : Formula ι → ℕ
  | .var _ | .unit => tariff (v+2)
  | .neg a => bill tariff v a + tariff ((nodes a+1)*v+2)
  | .plus a b | .times a b =>
      bill tariff v a + bill tariff v b + tariff ((nodes a+nodes b+1)*v+2)

theorem bill_bound {tariff : ℕ → ℕ} (ht : Monotone tariff) (v : ℕ)
    (a : Formula ι) {m : ℕ} (hm : nodes a ≤ m) :
    bill tariff v a ≤ nodes a * tariff (m*v+2) := by
  induction a with
  | var i | unit =>
    simp only [nodes] at hm
    simp only [bill,nodes,one_mul]
    exact ht (by simpa using Nat.add_le_add_right (Nat.mul_le_mul_right v hm) 2)
  | neg a ih =>
    simp only [nodes] at hm
    simp only [bill,nodes,Nat.add_mul,one_mul]
    apply Nat.add_le_add (ih (by omega))
    exact ht (by simpa [Nat.add_mul] using Nat.add_le_add_right (Nat.mul_le_mul_right v hm) 2)
  | plus a b ha hb | times a b ha hb =>
    simp only [nodes] at hm
    simp only [bill,nodes,Nat.add_mul,one_mul]
    apply Nat.add_le_add (Nat.add_le_add (ha (by omega)) (hb (by omega)))
    exact ht (by simpa [Nat.add_mul] using Nat.add_le_add_right (Nat.mul_le_mul_right v hm) 2)

def weight (fs : List (Formula ι)) : ℕ := (fs.map nodes).sum + fs.length + 1

theorem book_bound {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    {tariff : ℕ → ℕ} (ht : Monotone tariff) (fs : List (Formula ι)) :
    let c := weight fs
    (fs.map (run x)).length ≤ c ∧ height (c*v) (fs.map (run x)) ∧
    (fs.map (bill tariff v)).sum ≤ c * tariff (c*v+2) := by
  have hn : ∀ f ∈ fs, nodes f ≤ weight fs := by
    intro f hf
    have h := List.single_le_sum (fun n _ => Nat.zero_le n) _ (List.mem_map_of_mem (f:=nodes) hf)
    unfold weight
    omega
  refine ⟨by simp [weight]; omega, ?_, ?_⟩
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    exact (formula_height hv hx f).trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (hn _ hf)))
  · let c := weight fs
    have aux (gs : List (Formula ι)) (h : ∀ f ∈ gs, nodes f ≤ c) :
        (gs.map (bill tariff v)).sum ≤ (gs.map nodes).sum * tariff (c*v+2) := by
      induction gs with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons,Nat.add_mul]
        exact Nat.add_le_add (bill_bound ht v _ (h a (by simp)))
          (ih (fun f hf => h _ (List.mem_cons_of_mem a hf)))
    exact (aux _ hn).trans (Nat.mul_le_mul_right _ (by unfold weight;omega))


/-- Polynomial and probe programs. The query variable is `none`.
Entries may include the scale of the dyadic grid amongst the input
integers, or its powers via formulae. -/
structure Job (ι : Type) where
  coefficients : List (Formula ι)
  probe : List (Formula (Option ι))
  leftVariation : ℕ

def variations : ℤ → List ℤ → ℕ
  | _, [] => 0
  | prev, a::l =>
    if a = 0 then variations prev l
    else (if (prev < 0 ∧ 0 < a) ∨ (0 < prev ∧ a < 0) then 1 else 0) + variations a l

def rootCount (j : Job ι) (x : ι → ℤ) (q : ℤ) :=
  j.leftVariation - variations 0 (j.probe.map (run (fun i => i.elim q x)))

def clock (j : Job ι) (v : ℕ) := 2 * (weight j.coefficients * v) + 6

def trace (j : Job ι) (x : ι → ℤ) (k v : ℕ) :=
  isolate (rootCount j x) k (weight j.coefficients * v)

/-- All actual operands of the probe programs fit the declared bound,
including the adaptive dyadic endpoints. -/
theorem probe_width {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    (j : Job ι) (k : ℕ) (q : ℤ) (hq : q ∈ (trace j x k v).2) :
    height (weight j.probe * clock j v)
      (j.probe.map (run (fun i => i.elim q x))) := by
  have hc : v ≤ clock j v := by
    have h : 1 ≤ weight j.coefficients := by unfold weight;omega
    unfold clock
    have := Nat.mul_le_mul_right v h
    omega
  have hin : ∀ i : Option ι, |i.elim q x| ≤ 2 ^ clock j v := by
    rintro (_|i)
    · exact ((isolation_budget (rootCount j x) k (weight j.coefficients*v)).2.1 q hq).trans
        (pow_le_pow_right₀ (by decide) (by unfold clock;omega))
    · exact (hx i).trans (pow_le_pow_right₀ (by decide) hc)
  exact (book_bound (hv.trans hc) hin (tariff:=id) monotone_id j.probe).2.1

def school (A n : ℕ) := A * n^2

def fast (A e n : ℕ) := A * n * (Nat.log 2 n + 1)^e

theorem school_mono (A : ℕ) : Monotone (school A) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem fast_mono (A e : ℕ) : Monotone (fast A e) :=
  fun _ _ h => Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) _)

theorem log_scale {C v : ℕ} (hC : 1 ≤ C) (hv : 1 ≤ v) :
    Nat.log 2 (C*v) + 1 ≤ (Nat.log 2 C + 2) * (Nat.log 2 v + 1) := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
  have hr := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  have bound := Nat.mul_lt_mul_of_lt_of_lt hl hr
  rw [← pow_add] at bound
  have := Nat.log_lt_of_lt_pow (by positivity : C*v ≠ 0) bound
  nlinarith

theorem fast_scale (A e : ℕ) {C v : ℕ} (hC : 1 ≤ C) (hv : 1 ≤ v) :
    fast A e (C*v) ≤ fast (A*C*(Nat.log 2 C+2)^e) e v := by
  unfold fast
  refine (Nat.mul_le_mul_left (A*(C*v))
    (Nat.pow_le_pow_left (log_scale hC hv) e)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- School cost in a fixed-width implementation. Eight integer operations
per item cover the comparisons, zero suppression and update of variations.
The four additional steps cover the pivot, subtraction, rank test and update.
The constant A covers the elementary signed operations at the specified
width. The fixed ranks and minus-infinity count must also fit that width. -/
def slowBill (A : ℕ) (j : Job ι) (x : ι → ℤ) (k v : ℕ) :=
  let u := clock j v
  let m := weight j.probe
  let t := school A
  (j.coefficients.map (bill t v)).sum + t u +
  (trace j x k v).2.length *
    ((j.probe.map (bill t u)).sum + (8*m+4)*t (m*u+2))

/-- Uses the external univariate tariff of (11.3), with two extra bits
in the requested precision and in coefficient storage. -/
def msw (n τ κ : ℕ) := n^3 + n^2*τ + n*κ

def fastBill (A e : ℕ) (j : Job ι) (v : ℕ) :=
  let n := j.coefficients.length
  let h := weight j.coefficients * v
  (j.coefficients.map (bill (fast A e) v)).sum +
    fast A e (2*h+6) + fast A e (msw n (h+2) (h+5))

def fastSize (j : Job ι) :=
  let d := weight j.coefficients
  let n := j.coefficients.length
  2*d+6 + msw n (d+2) (d+5)

theorem fast_bound (A e : ℕ) (j : Job ι) {v : ℕ} (hv : 1 ≤ v) :
    let C := fastSize j
    fastBill A e j v ≤ fast ((weight j.coefficients+2)* (A*C*(Nat.log 2 C+2)^e)) e v := by
  let d := weight j.coefficients
  let n := j.coefficients.length
  let C := fastSize j
  have c : C = 2*d+6 + msw n (d+2) (d+5) := rfl
  have hC : 1 ≤ C := by omega
  have cb := (book_bound hv (x:=fun _ : ι => 0) (fun _ => by simp)
    (fast_mono A e) j.coefficients).2.2
  have u : 2*(d*v)+6 ≤ C*v := by
    rw [c, Nat.add_mul, Nat.add_mul (2*d), Nat.mul_assoc];omega
  have w : msw n (d*v+2) (d*v+5) ≤ C*v := by
    rw [c,Nat.add_mul]
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold msw
    have vn : n^3 ≤ n^3*v := by simpa using Nat.mul_le_mul_left (n^3) hv
    have v₂ := Nat.mul_le_mul_left (n^2) (show d*v+2 ≤ (d+2)*v by rw [add_mul];omega)
    have v₅ := Nat.mul_le_mul_left n (show d*v+5 ≤ (d+5)*v by rw [add_mul];omega)
    simp only [add_mul,mul_assoc] at *
    exact Nat.add_le_add (Nat.add_le_add vn v₂) v₅
  have a := cb.trans (Nat.mul_le_mul_left _ (fast_mono A e
    (show d*v+2 ≤ C*v by omega)))
  unfold fastBill
  refine (Nat.add_le_add (Nat.add_le_add a (fast_mono A e u)) (fast_mono A e w)).trans ?_
  calc
    _ = (d+2) * fast A e (C*v) := by change d*_+_+_ = _;ring
    _ ≤ (d+2) * fast (A*C*(Nat.log 2 C+2)^e) e v :=
      Nat.mul_le_mul_left _ (fast_scale A e hC hv)
    _ = _ := by change _ = fast ((d+2)* (A*C*(Nat.log 2 C+2)^e)) e v; unfold fast;ring


def slowSize (A : ℕ) (j : Job ι) :=
  let d := weight j.coefficients
  let m := weight j.probe
  let C := (m+1)*(2*d+6)+2
  (d+1 + (2*d+6)*(m+(8*m+4))) * A * C^2

theorem slow_bound (A : ℕ) (j : Job ι) (x : ι → ℤ) (k : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    slowBill A j x k v ≤ slowSize A j * v^3 := by
  let d := weight j.coefficients
  let m := weight j.probe
  let u := clock j v
  let C := (m+1)*(2*d+6)+2
  let T := school A (C*v)
  have eu : u = 2*(d*v)+6 := rfl
  have lu : 1 ≤ u := by omega
  have hu : u ≤ (2*d+6)*v := by rw [Nat.add_mul,Nat.mul_assoc];omega
  have ec : C*v = (m+1)*((2*d+6)*v) + 2*v := by unfold C; rw [add_mul,mul_assoc]
  have hu' := Nat.mul_le_mul_left (m+1) hu
  rw [Nat.add_mul,one_mul] at hu'
  have us : u ≤ C*v := by omega
  have ms : m*u+2 ≤ C*v := by omega
  have ds : d*v+2 ≤ C*v := by omega
  have d₁ := (book_bound hv (x:=fun _ : ι => 0) (fun _ => by simp)
    (school_mono A) j.coefficients).2.2
  have p₁ := (book_bound lu (x:=fun _ : Option ι => 0) (fun _ => by simp)
    (school_mono A) j.probe).2.2
  have db := d₁.trans (Nat.mul_le_mul_left _ (school_mono A ds))
  have pb := p₁.trans (Nat.mul_le_mul_left _ (school_mono A ms))
  have tr : (trace j x k v).2.length ≤ (2*d+6)*v := by
    unfold trace
    rw [(isolation_budget _ k _).1]
    change 2*(d*v)+5 ≤ _
    omega
  unfold slowBill
  refine (Nat.add_le_add (Nat.add_le_add db (school_mono A us))
    (Nat.mul_le_mul tr (Nat.add_le_add pb (Nat.mul_le_mul_left _ (school_mono A ms))))).trans ?_
  calc
    _ = (d+1+(2*d+6)*v*(m+(8*m+4))) * T := by
      change d*T+T+(2*d+6)*v*(m*T+(8*m+4)*T) = _
      ring
    _ ≤ ((d+1)*v+(2*d+6)*v*(m+(8*m+4))) * T :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (d+1) hv) _)
    _ = _ := by
      change _ = (d+1+(2*d+6)*(m+(8*m+4)))*A*C^2*v^3
      unfold T school
      ring

/-- The selected value must be a real root, with its rank certified by
the variations. Only the rank predicate at the actual search grid matters.
No simplicity or square-freeness of the annihilator is required here. -/
def certified (j : Job ι) (x : ι → ℤ) (k v : ℕ) (y : ℝ) :=
  (∃ a ∈ j.coefficients.map (run x), a ≠ 0) ∧
  horner y (j.coefficients.map (run x)) = 0 ∧
  ∀ q : ℤ, rootCount j x q < k ↔ (q:ℝ) < 2^(weight j.coefficients * v+3) * y

theorem execute {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    {j : Job ι} {k : ℕ} {y : ℝ} (hc : certified j x k v y) :
    let m := (trace j x k v).1
    |(m:ℝ) - 2^(weight j.coefficients*v+3)*y| ≤ 1 ∧
    (classify m = 1 ↔ 0 < y) ∧ (classify m = -1 ↔ y < 0) ∧
    (classify m = 0 ↔ y = 0) := by
  have p : presents (weight j.coefficients*v) (j.coefficients.map (run x)) y :=
    ⟨(book_bound hv hx (tariff:=id) monotone_id j.coefficients).2.1,hc.1,hc.2.1⟩
  exact ⟨isolation_error p hc.2.2,isolated_sign p hc.2.2⟩


/-! ## Height propagation through algebraic extensions

Work over the integer polynomial ring in the original input coordinates.
The ambient algebra B can be an entire family of targets on one branch.
A single integral dependence relation then works for every specialization
of that branch. In particular, the coefficients below cannot depend on
the requested precision or the selected target. -/

open Polynomial

section Tower
variable (R : Type) {B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- A symbolic denominator, nowhere zero on this branch, makes the
element integral over the *original* ring. -/
def Scaled (y : B) :=
  ∃ d : R, IsUnit (algebraMap R B d) ∧ IsIntegral R (algebraMap R B d * y)

theorem scaled_rational (a d : R) {y : B} (hd : IsUnit (algebraMap R B d))
    (hy : algebraMap R B d * y = algebraMap R B a) : Scaled R y :=
  ⟨d,hd,hy.symm ▸ (isIntegral_algebraMap (R:=R) (A:=B) (x:=a))⟩

variable {R} {y z : B}

theorem scaled_add (hy : Scaled R y) (hz : Scaled R z) : Scaled R (y+z) := by
  obtain ⟨d,hd,hy⟩ := hy
  obtain ⟨e,he,hz⟩ := hz
  refine ⟨d*e,by rw [map_mul];exact hd.mul he, ?_⟩
  rw [map_mul, show algebraMap R B d * algebraMap R B e * (y + z) =
    algebraMap R B e * (algebraMap R B d * y) + algebraMap R B d * (algebraMap R B e * z)
    by ring]
  exact (isIntegral_algebraMap.mul hy).add (isIntegral_algebraMap.mul hz)

theorem scaled_mul (hy : Scaled R y) (hz : Scaled R z) : Scaled R (y*z) := by
  obtain ⟨d,hd,hy⟩ := hy
  obtain ⟨e,he,hz⟩ := hz
  refine ⟨d*e,by rw [map_mul];exact hd.mul he, ?_⟩
  rw [map_mul,mul_mul_mul_comm]
  exact hy.mul hz

theorem scaled_neg (hy : Scaled R y) : Scaled R (-y) := by
  obtain ⟨d,hd,hy⟩ := hy
  exact ⟨d,hd,by rw [mul_neg];exact hy.neg⟩

theorem common_denominator {α : Type} (s : Finset α) (a : α → B)
    (ha : ∀ i ∈ s, Scaled R (a i)) :
    ∃ d : R, IsUnit (algebraMap R B d) ∧ ∀ i ∈ s, IsIntegral R (algebraMap R B d * a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d,hd,hi⟩ := ha i (by simp)
    obtain ⟨e,he,hs⟩ := ih (fun j hj => ha _ (Finset.mem_insert_of_mem hj))
    refine ⟨d*e,by rw [map_mul];exact hd.mul he, ?_⟩
    intro j hj
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl|h
    · rw [mul_comm (algebraMap R B d),mul_assoc]
      exact isIntegral_algebraMap.mul hi
    · rw [mul_assoc]
      exact isIntegral_algebraMap.mul (hs _ h)

/-- A polynomial with integral coefficients, after clearing the common
denominator of a monic equation. This transitivity step works without
linear disjointness of coefficient fields. -/
theorem scaled_root (p : (integralClosure R B)[X]) (d : R)
    (hd : IsUnit (algebraMap R B d))
    (hl : algebraMap (integralClosure R B) B p.leadingCoeff = algebraMap R B d)
    (hp : aeval y p = 0) : Scaled R y := by
  have h := isIntegral_leadingCoeff_smul p y hp
  rw [Algebra.smul_def,hl] at h
  exact ⟨d,hd,isIntegral_trans _ h⟩

theorem integral_eval (hy : IsIntegral R y) (p : R[X]) :
    IsIntegral R (aeval y p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C];exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c _ =>
    rw [map_mul,aeval_C,map_pow,aeval_X]
    exact isIntegral_algebraMap.mul (hy.pow (n+1))

/-- On the branch on which the first surviving coefficient is nonzero,
inversion costs one change of symbolic denominator. The polynomial p
is allowed to have had any number of zero coefficients removed. -/
theorem scaled_inverse {d : R} (hy : IsIntegral R (algebraMap R B d * y))
    (hz : y * z = 1) (p : R[X]) (hp : aeval (algebraMap R B d * y) p = 0)
    (ha : IsUnit (algebraMap R B (p.coeff 0))) : Scaled R z := by
  refine ⟨p.coeff 0,ha,?_⟩
  have h := congrArg (aeval (algebraMap R B d * y)) (X_mul_divX_add p)
  rw [map_add,map_mul,aeval_X,aeval_C,hp] at h
  rw [show algebraMap R B (p.coeff 0) * z =
      -(algebraMap R B d * aeval (algebraMap R B d * y) p.divX) by
        rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
        rw [neg_mul, mul_right_comm _ _ z, mul_assoc _ y, hz, mul_one]]
  exact (isIntegral_algebraMap.mul (integral_eval hy _)).neg

end Tower


abbrev Symbols (ι : Type) := MvPolynomial ι ℤ

theorem const_formula (ι : Type) (z : ℤ) :
    ∃ f : Formula ι, ∀ x, run x f = z := by
  have h (n : ℕ) : ∃ f : Formula ι, ∀ x, run x f = n := by
    induction n with
    | zero => exact ⟨.plus .unit (.neg .unit),by simp [run]⟩
    | succ n ih =>
      obtain ⟨f,hf⟩ := ih
      exact ⟨.plus f .unit,by simp [run,hf]⟩
  cases z with
  | ofNat n => exact h n
  | negSucc n =>
    obtain ⟨f,hf⟩ := h (n+1)
    exact ⟨.neg f,by simp [run,hf];omega⟩

theorem symbolic_formula (a : Symbols ι) :
    ∃ f : Formula ι, ∀ x, run x f = MvPolynomial.eval x a := by
  induction a using MvPolynomial.induction_on with
  | C z => simpa only [MvPolynomial.eval_C] using const_formula ι z
  | add a b ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨.plus f g,by simp [run,hf,hg]⟩
  | mul_X a i ha =>
    obtain ⟨f,hf⟩ := ha
    exact ⟨.times f (.var i),by simp [run,hf,MvPolynomial.eval_X]⟩

def realEval (x : ι → ℤ) : Symbols ι →+* ℝ :=
  (Int.castRingHom ℝ).comp (MvPolynomial.eval x)

/-- Compile all coefficients *once*, allowing degree drops upon specialization. -/
theorem symbolic_horner (p : (Symbols ι)[X]) :
    ∃ fs : List (Formula ι), ∀ x,
    (∀ t : ℝ, horner t (fs.map (run x)) = p.eval₂ (realEval x) t) ∧
    ((∀ a ∈ fs.map (run x), a = 0) → p.map (MvPolynomial.eval x) = 0) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hp : p = 0
    · exact ⟨[],by simp [hp,horner]⟩
    obtain ⟨f,hf⟩ := symbolic_formula (p.coeff 0)
    by_cases he : n = 0
    · have hp' := eq_C_of_natDegree_eq_zero (hn.trans he)
      refine ⟨[f],fun x => ⟨fun t => ?_, ?_⟩⟩
      · rw [hp',eval₂_C]
        simp [horner,hf,realEval]
      · intro h
        have ht := h _ (by simp : run x f ∈ [f].map (run x))
        rw [hf] at ht
        rw [hp',map_C,ht,map_zero]
    obtain ⟨gs,hg⟩ := ih p.divX.natDegree (by rw [natDegree_divX_eq_natDegree_tsub_one,hn];omega)
      p.divX rfl
    refine ⟨f::gs, fun x => ⟨fun t => ?_,?_⟩⟩
    · have h := congrArg (eval₂ (realEval x) t) (X_mul_divX_add p)
      rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,add_comm] at h
      simp only [List.map_cons,horner,hf,(hg x).1]
      exact h
    · intro h
      have hu := h (run x f) (by simp)
      rw [hf] at hu
      have ht := (hg x).2 (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hy := congrArg (Polynomial.map (MvPolynomial.eval x)) (X_mul_divX_add p)
      rw [Polynomial.map_add,Polynomial.map_mul,ht,map_C,hu,map_zero,mul_zero,zero_add] at hy
      exact hy.symm

/-- Uniform degree, height and sign precision on a symbolic branch.
The same formula book works for every integer input, precision, and real
specialization extending evaluation at those integers. -/
theorem chain_height {B : Type} [CommRing B] [Algebra (Symbols ι) B]
    {y : B} (hy : Scaled (Symbols ι) y) :
    ∃ fs : List (Formula ι), ∀ (x : ι → ℤ) (v : ℕ) (_ : 1 ≤ v)
      (_ : ∀ i, |x i| ≤ 2^v) (σ : B →+* ℝ),
      σ.comp (algebraMap (Symbols ι) B) = realEval x →
      (fs.map (run x)).length ≤ weight fs ∧
      presents (weight fs*v) (fs.map (run x)) (σ y) := by
  obtain ⟨d,hd,p,hmonic,hp⟩ := hy
  obtain ⟨fs,hf⟩ := symbolic_horner (p.comp (C d * X))
  refine ⟨fs, ?_⟩
  intro x v hv hx σ hσ
  have hw := book_bound hv hx (tariff:=id) monotone_id fs
  refine ⟨hw.1,hw.2.1,?_,?_⟩
  · have hn : MvPolynomial.eval x d ≠ 0 := by
      have h := (hd.map σ).ne_zero
      change σ.comp (algebraMap (Symbols ι) B) d ≠ 0 at h
      rw [hσ] at h
      intro he
      exact h (by simp [realEval,he])
    by_contra! hz
    have hu := (hf x).2 hz
    rw [map_comp,Polynomial.map_mul,map_C,map_X,comp_eq_zero_iff] at hu
    have hbad := (hu.resolve_left (hmonic.map _).ne_zero).2
    have hdeg := natDegree_C_mul_X _ hn
    rw [hbad,natDegree_C] at hdeg
    contradiction
  · rw [(hf x).1,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
    have h := congrArg σ hp
    rw [hom_eval₂,hσ,map_mul,map_zero] at h
    rw [← RingHom.comp_apply,hσ] at h
    exact h


section Closure
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- A root of an arbitrary monic equation in earlier algebraic values.
No separation of roots is assumed. The proof builds the common denominator
and lifted equation, hence handles dependent coefficients as well. -/
theorem scaled_choice [Nontrivial B] {n : ℕ} (a : Fin n → B)
    (ha : ∀ i, Scaled R (a i)) {y : B}
    (hy : (∑ i, a i * y^(i:ℕ)) + y^n = 0) :
    Scaled R y := by
  classical
  obtain ⟨d,hd,h⟩ := common_denominator Finset.univ a (fun i _ => ha i)
  let D : integralClosure R B := ⟨algebraMap R B d,isIntegral_algebraMap⟩
  let g (i : Fin n) : integralClosure R B :=
    ⟨algebraMap R B d * a i,h i (Finset.mem_univ i)⟩
  let P := ∑ i, C (g i) * X^(i:ℕ)
  have hD : D ≠ 0 := by
    intro h0
    exact hd.ne_zero (congrArg (algebraMap (integralClosure R B) B) h0)
  have low (s : Finset (Fin n)) :
      degree (∑ i ∈ s, C (g i) * X^(i:ℕ)) < (n : WithBot ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp; exact WithBot.bot_lt_coe _
    | @insert i s hne ih =>
      rw [Finset.sum_insert hne]
      exact (degree_add_le _ _).trans_lt
        (max_lt ((degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)) ih)
  refine scaled_root (P + C D * X^n) d hd ?_ ?_
  · have lt : degree P < degree (C D * X^n) := by
      rw [degree_C_mul_X_pow n hD]
      exact low _
    rw [leadingCoeff_add_of_degree_lt lt,leadingCoeff_C_mul_X_pow]
    rfl
  · simp only [P,map_add,map_sum,map_mul,aeval_C,map_pow,aeval_X]
    change (∑ i, (algebraMap R B d * a i) * y^(i:ℕ)) + algebraMap R B d * y^n = 0
    simp only [mul_assoc, ← Finset.mul_sum, ← mul_add,hy,mul_zero]

/-- Removing a vanishing constant term from a defining polynomial does
not lose a guarded nonzero root. -/
theorem peel {z : B} (hz : IsUnit z) (p : R[X]) (hp : aeval z p = 0)
    (h0 : algebraMap R B (p.coeff 0) = 0) : aeval z p.divX = 0 := by
  have h := congrArg (aeval z) (X_mul_divX_add p)
  rw [map_add,map_mul,aeval_X,aeval_C,h0,hp,add_zero] at h
  exact hz.mul_right_inj.mp (by rw [h,mul_zero])

/-- For a single field specialization, the nonzero constant branch is
always reached in at most natDegree iterations. -/
theorem strip {F : Type} [Field F] [Algebra R F] (z : F) (hz : z ≠ 0)
    (p : R[X]) (hp : aeval z p = 0) (hm : p.Monic) :
    ∃ k ≤ p.natDegree, aeval z (divX^[k] p) = 0 ∧
        algebraMap R F ((divX^[k] p).coeff 0) ≠ 0 := by
  letI : Nontrivial R := (algebraMap R F).domain_nontrivial
  have general (q : R[X]) (hq : aeval z q = 0)
      (hmq : algebraMap R F q.leadingCoeff ≠ 0) :
      ∃ k ≤ q.natDegree, aeval z (divX^[k] q) = 0 ∧
        algebraMap R F ((divX^[k] q).coeff 0) ≠ 0 := by
    induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
    | h n ih =>
      by_cases he : algebraMap R F (q.coeff 0) = 0
      · have hn0 : n ≠ 0 := by
          intro h0
          exact hmq (by rw [leadingCoeff,hn,h0,he])
        have hdeg : q.divX.natDegree < n := by rw [natDegree_divX_eq_natDegree_tsub_one,hn];omega
        have hl : q.divX.leadingCoeff = q.leadingCoeff := by
          rw [leadingCoeff,leadingCoeff,coeff_divX,natDegree_divX_eq_natDegree_tsub_one,hn,
            Nat.sub_add_cancel (by omega : 1 ≤ n)]
        obtain ⟨k,hk,h1,h2⟩ := ih q.divX.natDegree hdeg q.divX
          (peel (isUnit_iff_ne_zero.mpr hz) q hq he) (by rw [hl];exact hmq) rfl
        exact ⟨k+1,by omega,h1,h2⟩
      · exact ⟨0,Nat.zero_le _,hq,he⟩
  exact general p hp (by rw [hm.leadingCoeff,map_one];exact one_ne_zero)
end Closure


/-! ## Branch order and aggregate bounds -/

variable {α : Type}

/-- The order is the input list order, including any infinity chart
as the final entry. Equality is rejected by the strict physical test. -/
def first (accept : α → Bool) : List α → Option α
  | [] => none
  | a::l => if accept a then some a else first accept l

theorem first_spec {P : α → Prop} {accept : α → Bool}
    (ok : ∀ a, accept a = true ↔ P a) {l : List α} (hit : ∃ a ∈ l, P a) :
    ∃ a pre post, first accept l = some a ∧ l = pre ++ a::post ∧
      (∀ b ∈ pre, ¬P b) ∧ P a := by
  induction l with
  | nil => simp at hit
  | cons a l ih =>
    by_cases h : accept a = true
    · exact ⟨a,[],l,by simp [first,h],rfl,by simp,(ok _).1 h⟩
    · have ha := mt (ok _).2 h
      obtain ⟨b,hb,pb⟩ := hit
      have hm := (List.mem_cons.mp hb).resolve_left (by rintro rfl; contradiction)
      obtain ⟨c,u,w,hc,hl,hu,pc⟩ := ih ⟨b,hm,pb⟩
      exact ⟨c,a::u,w,by simp [first,h,hc],by rw [hl];rfl,by simp [ha];exact hu,pc⟩

def acceptPositive (x : ι → ℤ) (v : ℕ) (job : α → Job ι) (rank : α → ℕ) (a : α) :=
  decide (classify (trace (job a) x (rank a) v).1 = 1)

open SU8.Projection in
theorem first_physical {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v)
    (job : α → Job ι) (rank : α → ℕ)
    (p r : α → Triple ℝ) (P₀ P₁ q : α → ℝ → ℝ)
    (ha : ∀ a, (mult (p a) (r a)).adjugate 2 0 ≠ 0)
    (hd : ∀ a, (mult (p a) (r a)).det = 0)
    (hr : ∀ a, Reduction (p a) (r a) (P₀ a) (P₁ a) (q a))
    (hn : ∀ a, P₁ a (lift (p a) (r a)) ≠ 0)
    (hc : ∀ a, certified (job a) x (rank a) v
      (-P₀ a (lift (p a) (r a)) / P₁ a (lift (p a) (r a))))
    (l : List α) :
    let physical := fun a => ∃ u ρ : ℝ, 0 < ρ ∧ cubic (p a) u = 0 ∧ ρ^2 = q a u ∧
      P₀ a u + ρ * P₁ a u = 0
    (∃ a ∈ l, physical a) →
    ∃ a pre post, first (acceptPositive x v job rank) l = some a ∧ l = pre ++ a::post ∧
      (∀ b ∈ pre, ¬physical b) ∧ physical a := by
  intro physical hit
  refine first_spec (P:=physical) ?_ hit
  intro a
  unfold acceptPositive
  rw [decide_eq_true_eq]
  exact (execute hv hx (hc a)).2.1.trans
    (physical_iff (ha a) (hd a) (hr a) (hn a)).symm

/-- Charged prefix of a scan, including the successful candidate. -/
def scanBill (accept : α → Bool) (cost : α → ℕ) : List α → ℕ
  | [] => 0
  | a::l => cost a + if accept a then 0 else scanBill accept cost l

def fastConst (A e : ℕ) (j : Job ι) :=
  (weight j.coefficients+2)*(A*fastSize j*(Nat.log 2 (fastSize j)+2)^e)

theorem scan_bound (accept : α → Bool) {cost K : α → ℕ} {t : ℕ}
    (bound : ∀ a, cost a ≤ K a * t) (l : List α) :
    scanBill accept cost l ≤ (l.map K).sum * t := by
  induction l with
  | nil => simp [scanBill]
  | cons a l ih =>
    rw [scanBill,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (bound _) (by split;exact Nat.zero_le _;exact ih)

/-- A fixed list of jobs includes all occupied ranks and all residual
tests. Constant factors depend on the list and the integer tariffs,
independently of the target, proximity of roots and selected prefix.
Setting accept constantly false charges the entire list. -/
theorem schedule_bound (A e p : ℕ) (job : α → Job ι) (rank : α → ℕ)
    (x : ι → ℤ) (accept : α → Bool) (l : List α) :
    let v := p+1
    let S := (l.map (fun a => slowSize A (job a))).sum
    let F := (l.map (fun a => fastConst A e (job a))).sum
    scanBill accept (fun a => slowBill A (job a) x (rank a) v) l ≤ S*v^3 ∧
    scanBill accept (fun a => fastBill A e (job a) v) l ≤ fast F e v := by
  refine ⟨scan_bound accept (fun a => slow_bound A (job a) x (rank a) (Nat.succ_pos p)) l,?_⟩
  let t := (p+1)*(Nat.log 2 (p+1)+1)^e
  have h (a : α) : fastBill A e (job a) (p+1) ≤ fastConst A e (job a) * t := by
    unfold t fastConst
    rw [← Nat.mul_assoc]
    exact fast_bound A e (job a) (Nat.succ_pos p)
  unfold fast
  rw [Nat.mul_assoc]
  exact scan_bound accept h l

theorem request_bound (A e p B F core setup : ℕ)
    (hc : core ≤ fast F e (p+1))
    (hs : setup ≤ fast A e (B+p+1)) :
    setup+core ≤ fast (A+F) e (B+p+1) := by
  have hl := hc.trans (fast_mono F e (by omega : p+1 ≤ B+p+1))
  exact (Nat.add_le_add hs hl).trans (le_of_eq (by unfold fast;ring))


/-! ## A fully instantiated algebraic operation

An explicit positive square-root gate, allowing a zero radicand. A repeated
root at zero does not require a separate numerical heuristic. The integer
input indexed by s is the scale 2^v; it fits the initial height budget. -/

def fpower (f : Formula ι) : ℕ → Formula ι
  | 0 => .unit
  | n+1 => .times (fpower f n) f

theorem fpower_run (f : Formula ι) (x : ι → ℤ) (n : ℕ) :
    run x (fpower f n) = (run x f)^n := by
  induction n with
  | zero => simp [run,fpower]
  | succ n ih => simp [run,fpower,ih,pow_succ]

def radical (i j s : ι) : Job ι :=
  let coeffs : List (Formula ι) := [.neg (.var i),.plus .unit (.neg .unit),.var j]
  let t : Formula (Option ι) := .var none
  let g : Formula (Option ι) :=
    .times (fpower (.var (some s)) (weight coeffs)) (fpower (.plus .unit .unit) 3)
  ⟨coeffs,[.plus (.times (.var (some j)) (.times t t))
    (.neg (.times (.var (some i)) (.times g g))),t,.unit],2⟩

theorem three_signs (a q : ℤ) :
    2 - variations 0 [a,q,1] < 2 ↔ a < 0 ∨ q < 0 := by
  simp only [variations]
  split_ifs <;> omega

theorem sqrt_compare (a b q g : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (hg : 0 < g) :
    b*(q*q) + -(a*(g*g)) < 0 ∨ q < 0 ↔
    (q:ℝ) < g * Real.sqrt ((a:ℝ)/b) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  by_cases h : q < 0
  · have h' : (q:ℝ) < 0 := by exact_mod_cast h
    exact iff_of_true (.inr h) (h'.trans_le (by positivity))
  have h' : 0 ≤ (q:ℝ) := by exact_mod_cast le_of_not_gt h
  rw [or_iff_left h, ← sq_lt_sq₀ h' (by positivity : 0 ≤ (g:ℝ)*Real.sqrt ((a:ℝ)/b)),
    mul_pow,Real.sq_sqrt (div_nonneg ha' hb'.le), ← mul_div_assoc,lt_div_iff₀ hb']
  have h₁ : b*(q*q) + -(a*(g*g)) < 0 ↔ b*(q*q) < a*(g*g) := by omega
  rw [h₁,mul_comm b,mul_comm a, ← sq, ← sq]
  exact_mod_cast Iff.rfl

theorem radical_certified {x : ι → ℤ} {v : ℕ} {i j s : ι} (ha : 0 ≤ x i)
    (hb : 0 < x j) (hs : x s = 2^v) :
    certified (radical i j s) x 2 v (Real.sqrt ((x i : ℝ)/x j)) := by
  have hb' : 0 < (x j : ℝ) := by exact_mod_cast hb
  have ha' : 0 ≤ (x i : ℝ) := by exact_mod_cast ha
  refine ⟨?_,?_⟩
  · exact ⟨x j,by simp [radical,run],hb.ne'⟩
  · constructor
    · simp only [radical,List.map_cons,List.map_nil,run,horner]
      push_cast
      ring_nf
      rw [← div_eq_mul_inv,Real.sq_sqrt (div_nonneg ha' hb'.le)]
      field_simp
    · intro q
      let w := weight (radical i j s).coefficients
      have he : (x s)^w * ((1:ℤ)+1)^3 = 2^(w*v+3) := by
        rw [hs,← pow_mul,mul_comm v,pow_add];norm_num
      have h := sqrt_compare (x i) (x j) q (2^(w*v+3)) ha hb (by positivity)
      push_cast at h
      unfold rootCount
      simp only [radical,List.map_cons,List.map_nil,run,Option.elim,fpower_run]
      rw [three_signs]
      simp only [w,radical] at he h
      rw [he]
      exact h


theorem radical_end_to_end {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v)
    (hx : ∀ i, |x i| ≤ 2^v) {i j s : ι} (ha : 0 ≤ x i)
    (hb : 0 < x j) (hs : x s = 2^v) (A : ℕ) :
    let job := radical i j s
    let y := Real.sqrt ((x i : ℝ)/x j)
    let m := (trace job x 2 v).1
    |(m:ℝ) - 2^(weight job.coefficients*v+3)*y| ≤ 1 ∧
    (classify m = 0 ↔ y = 0) ∧ slowBill A job x 2 v ≤ slowSize A job * v^3 := by
  have h := execute hv hx (radical_certified ha hb hs)
  exact ⟨h.1,h.2.2.2,slow_bound A _ _ _ hv⟩

/-! ## Elementary arithmetic beneath the tariff

Numbers stand for little-endian words. Taking the low bit, reading the
tail and prepending a low bit are projections and wiring. One cell is
one bounded truth table (two input bits and carry, sum and carry out).
The counts are for Boolean circuit size, not the runtime of Lean's Nat.
For multiplication use one additional cell per bit to mask a partial
product; one extra cell reads the next multiplier digit. -/

def adc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, c => (c,0)
  | w+1,a,b,c =>
      let low := a%2+b%2+c
      let high := adc w (a/2) (b/2) (low/2)
      (low%2 + 2*high.1, high.2+1)

theorem adc_correct {w a b c : ℕ} (ha : a < 2^w) (hb : b < 2^w) (hc : c ≤ 1) :
    adc w a b c = (a+b+c,w) := by
  induction w generalizing a b c with
  | zero =>
    simp only [pow_zero] at ha hb
    simp [adc,show a = 0 by omega,show b = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at ha hb
    rw [adc]
    have h := ih (a:=a/2) (b:=b/2) (c:=(a%2+b%2+c)/2)
      (by omega) (by omega) (by omega)
    simp only [h,Prod.mk.injEq]
    exact ⟨by omega,trivial⟩

def binaryMul (w : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_ => (0,0)
  | n+1,a,b =>
    let prev := binaryMul w n a (b/2)
    let digit := if b%2=0 then 0 else a
    let sum := adc (w+n+1) (2*prev.1) digit 0
    (sum.1,prev.2 + sum.2 + w + 1)

theorem binaryMul_correct {w n a b : ℕ} (ha : a < 2^w) (hb : b < 2^n) :
    (binaryMul w n a b).1 = a*b ∧
    (binaryMul w n a b).2 ≤ n*(2*w+n+1) := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hb
    simp [binaryMul,show b=0 by omega]
  | succ n ih =>
    rw [pow_succ] at hb
    have hu : b/2 < 2^n := by omega
    obtain ⟨h1,h2⟩ := ih hu
    have hleft : 2*(binaryMul w n a (b/2)).1 < 2^(w+n+1) := by
      rw [h1,pow_succ,pow_add,mul_comm 2]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt ha hu) (by decide)
    have hright : (if b%2=0 then 0 else a) < 2^(w+n+1) := by
      have h := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+n+1 by omega))
      split <;> omega
    have h := adc_correct hleft hright (c:=0) (by decide)
    rw [binaryMul]
    simp only [h]; simp only [h1,add_zero]
    constructor
    · split
      · have h0 : b = 2*(b/2) := by omega
        exact (show _ = a * (2*(b/2)) by ring).trans (congrArg (a*·) h0.symm)
      · have h0 : b = 2*(b/2)+1 := by omega
        exact (show _ = a * (2*(b/2)+1) by ring).trans (congrArg (a*·) h0.symm)
    · nlinarith

theorem multiplication_tariff {w a b : ℕ} (hw : 1 ≤ w) (ha : a < 2^w) (hb : b < 2^w) :
    (binaryMul w w a b).1 = a*b ∧ (binaryMul w w a b).2 ≤ school 4 w := by
  obtain ⟨h1,h2⟩ := binaryMul_correct ha hb
  exact ⟨h1,h2.trans (by unfold school;nlinarith)⟩



/-- A quantitative interval guard for division. The factor is at most
2^(3*h+5); this bound remains valid for targets arbitrarily close to the
singular branch. The lower bound on the denominator is derived from its
annihilator. -/
theorem division_guard {a b a' b' δ : ℝ} {h : ℕ} {l m : List ℤ}
    (pa : presents h l a) (pb : presents h m b) (hb : b ≠ 0)
    (ha' : |a-a'| ≤ δ) (hb' : |b-b'| ≤ δ) (hd : 2*(2^h+1)*δ ≤ 1) :
    b' ≠ 0 ∧ |a/b-a'/b'| ≤ 2^(3*h+5)*δ := by
  let H := (2:ℝ)^h+1
  have pH : 0 < H := by unfold H;positivity
  have ed : 0 ≤ δ := (abs_nonneg _).trans ha'
  have gl : 1 ≤ |b| *H := root_gap pb hb
  have hb1 : 1 ≤ |b'| *(2*H) := by
    have tri : |b| ≤ δ + |b'| := by
      linarith [abs_sub_abs_le_abs_sub b b']
    have step := mul_le_mul_of_nonneg_right tri pH.le
    change 2*H*δ ≤ 1 at hd
    linarith only [step,gl,hd]
  have hb0 : b' ≠ 0 := by intro h0; norm_num [h0] at hb1
  refine ⟨hb0,?_⟩
  have denom : 1 ≤ |b*b'| * (2*H^2) := by
    rw [abs_mul]
    have hh := mul_le_mul gl hb1 (by norm_num) (by positivity)
    linarith only [hh]
  have num : |a*b'-a'*b| ≤ 2*H*δ := by
    rw [show a*b'-a'*b = (-a)*(b-b') + b*(a-a') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg]
    have h1 := mul_le_mul (root_size pa) hb' (abs_nonneg _) pH.le
    have h2 := mul_le_mul (root_size pb) ha' (abs_nonneg _) pH.le
    change _ ≤ H*δ at h1 h2
    linarith only [h1,h2]
  have rate : 4*H^3 ≤ 2^(3*h+5) := by
    have hH : H ≤ 2^(h+1) := by
      unfold H
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=h)]
    have hu := pow_le_pow_left₀ pH.le hH 3
    rw [show 3*h+5 = 2+(h+1)*3 by omega,pow_add,pow_mul]
    norm_num
    linarith
  rw [div_sub_div _ _ hb hb0,mul_comm b a',abs_div,div_le_iff₀ (abs_pos.mpr (mul_ne_zero hb hb0))]
  calc
    _ ≤ 2*H*δ := num
    _ ≤ 2*H*δ * (|b*b'| *(2*H^2)) := le_mul_of_one_le_right (by positivity) denom
    _ = 4*H^3*δ * |b*b'| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rate ed) (abs_nonneg _)

end SU8.BitCost

