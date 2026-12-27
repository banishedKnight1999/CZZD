import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Cubical obstruction for the (2,1) zero principle. Work on a hemisphere
times a semicircle. The equatorial deck transformation changes p and q.
The semicircle deck transformation changes r. No triangulation library is used. -/
namespace SU8.Grid
open Finset
abbrev F := ZMod 2

structure Label where
  p : F
  q : F
  r : F

def sx (a : Label) : Label := ⟨a.p+1,a.q+1,a.r⟩
def sy (a : Label) : Label := ⟨a.p,a.q,a.r+1⟩
def edge (a b : Label) := a.q * (b.r - a.r)
def curl (a b c d : Label) := edge a b + edge b d - edge c d - edge a c
def flux (a b c d : Label) := a.p * curl a b c d

theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

theorem sx_flux (a b c d : Label) :
    flux a b c d + flux (sx a) (sx b) (sx c) (sx d) = curl a b c d := by
  have h : curl (sx a) (sx b) (sx c) (sx d) = curl a b c d := by
    simp only [curl, edge, sx]; ring
  unfold flux
  rw [h, ← add_mul]
  simp only [sx, ← add_assoc, twice, zero_add, one_mul]

theorem sy_flux (a b c d : Label) :
    flux (sy a) (sy b) (sy c) (sy d) = flux a b c d := by
  simp [flux, curl, edge, sy]

theorem cube (a b c d e f g h : Label)
    (hm : ∃ t : Label → F, (t = Label.p ∨ t = Label.q ∨ t = Label.r) ∧
      t b = t a ∧ t c = t a ∧ t d = t a ∧ t e = t a ∧
      t f = t a ∧ t g = t a ∧ t h = t a) :
    flux c d g h - flux a b e f =
    (flux b d f h - flux a c e g) + (flux e f g h - flux a b c d) := by
  rcases hm with ⟨t, ht, hb,hc,hd,he,hf,hg,hh⟩
  rcases ht with rfl | rfl | rfl
  · simp only [flux,hc,hb,he,curl]; ring
  · simp only [flux,curl,edge,hb,hc,hd,he,hf,hg]; ring
  · simp only [flux,curl,edge,hb,hc,hd,he,hf,hg,hh]; ring

abbrev Paint := ℕ → ℕ → ℕ → Label
def A (l : Paint) (i j k : ℕ) :=
  flux (l i j k) (l i (j+1) k) (l i j (k+1)) (l i (j+1) (k+1))
def B (l : Paint) (i j k : ℕ) :=
  flux (l i j k) (l (i+1) j k) (l i j (k+1)) (l (i+1) j (k+1))
def C (l : Paint) (i j k : ℕ) :=
  flux (l i j k) (l (i+1) j k) (l i (j+1) k) (l (i+1) (j+1) k)

def Flat (l : Paint) (n : ℕ) : Prop :=
  ∀ i < n+n, ∀ j < n, ∀ k < n, ∃ t : Label → F,
    (t = Label.p ∨ t = Label.q ∨ t = Label.r) ∧
    ∀ a b c : ℕ, a ≤ 1 → b ≤ 1 → c ≤ 1 →
      t (l (i+a) (j+b) (k+c)) = t (l i j k)

theorem conservation {l : Paint} {n : ℕ} (hl : Flat l n)
    (i j k : ℕ) (hi : i < n+n) (hj : j < n) (hk : k < n) :
    B l i (j+1) k - B l i j k = (A l (i+1) j k - A l i j k) +
      (C l i j (k+1) - C l i j k) := by
  obtain ⟨t, ht, h⟩ := hl i hi j hj k hk
  apply cube (l i j k) (l (i+1) j k) (l i (j+1) k) (l (i+1) (j+1) k)
    (l i j (k+1)) (l (i+1) j (k+1)) (l i (j+1) (k+1)) (l (i+1) (j+1) (k+1))
  exact ⟨t,ht,h 1 0 0 (by decide) (by decide) (by decide),
    h 0 1 0 (by decide) (by decide) (by decide),
    h 1 1 0 (by decide) (by decide) (by decide),
    h 0 0 1 (by decide) (by decide) (by decide),
    h 1 0 1 (by decide) (by decide) (by decide),
    h 0 1 1 (by decide) (by decide) (by decide),
    h 1 1 1 (by decide) (by decide) (by decide)⟩

structure Seam (l : Paint) (n : ℕ) : Prop where
  seam : ∀ j k, l (n+n) j k = l 0 j k
  pole : ∀ i k, l i n k = l 0 n k
  equator : ∀ i ≤ n, ∀ k, l (n+i) 0 k = sx (l i 0 k)
  endpt : ∀ i j, l i j n = sy (l i j 0)

def belt (l : Paint) (n j : ℕ) : F :=
  ∑ i ∈ range (n+n), ∑ k ∈ range n, B l i j k

theorem belt_step {l : Paint} {n : ℕ} (h : Seam l n) (hl : Flat l n) {j : ℕ} (hj : j < n) :
    belt l n (j+1) = belt l n j := by
  apply sub_eq_zero.mp
  unfold belt
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  trans ∑ i ∈ range (n+n), ∑ k ∈ range n, ((A l (i+1) j k - A l i j k) +
        (C l i j (k+1) - C l i j k))
  · refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    exact conservation hl i j k (mem_range.mp hi) hj (mem_range.mp hk)
  simp only [sum_add_distrib]
  have ha : (∑ i ∈ range (n+n), ∑ k ∈ range n,
      (A l (i+1) j k - A l i j k)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [sum_range_sub (fun i => A l i j k)]
    simp only [A,h.seam,sub_self]
  rw [ha, zero_add]
  apply sum_eq_zero
  intro i _
  rw [sum_range_sub (fun k => C l i j k)]
  simp only [C,h.endpt,sy_flux,sub_self]

theorem belt_zero {l : Paint} {n : ℕ} (h : Seam l n) (hl : Flat l n) :
    belt l n 0 = 0 := by
  have eq : ∀ j ≤ n, belt l n j = belt l n 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => exact (belt_step h hl hj).trans (ih (Nat.le_of_succ_le hj))
  rw [← eq n le_rfl]
  unfold belt
  refine sum_eq_zero fun i _ => sum_eq_zero fun k _ => ?_
  simp only [B, h.pole, flux, curl, edge]
  ring

def E (l : Paint) (i k : ℕ) := edge (l i 0 k) (l i 0 (k+1))
def H (l : Paint) (i k : ℕ) := edge (l i 0 k) (l (i+1) 0 k)
theorem belt_one {l : Paint} {n : ℕ} (h : Seam l n) : belt l n 0 = 1 := by
  unfold belt
  rw [sum_range_add, ← sum_add_distrib]
  trans ∑ i ∈ range n, ∑ k ∈ range n, ((E l (i+1) k - E l i k) -
    (H l i (k+1) - H l i k))
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hi' := mem_range.mp hi
    unfold B
    rw [Nat.add_assoc, h.equator i hi'.le, h.equator (i+1) hi',
        h.equator i hi'.le, h.equator (i+1) hi', sx_flux]
    unfold curl E H
    ring
  trans ∑ i ∈ range n, ∑ k ∈ range n, (E l (i+1) k - E l i k)
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_sub_distrib, sum_range_sub (H l i)]
    have ht : H l i n = H l i 0 := by simp [H,h.endpt,edge,sy]
    rw [ht,sub_self,sub_zero]
  rw [sum_comm]
  trans ∑ k ∈ range n, ((l 0 0 (k+1)).r - (l 0 0 k).r)
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_range_sub (fun i => E l i k)]
    have eq : ∀ k, l n 0 k = sx (l 0 0 k) := fun k => h.equator 0 (Nat.zero_le _) k
    simp only [E,eq,edge,sx]
    ring
  rw [sum_range_sub (fun k => (l 0 0 k).r),h.endpt]
  simp [sy]

theorem obstruction {l : Paint} {n : ℕ} (h : Seam l n) : ¬ Flat l n := by
  intro hf
  exact zero_ne_one ((belt_zero h hf).symm.trans (belt_one h))

end SU8.Grid
