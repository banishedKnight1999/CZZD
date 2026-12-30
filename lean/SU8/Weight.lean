import SU8.Radical
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-! Two simultaneous degree bounds. The first counts input powers
and the second assigns weight -1 to the input coordinate and 1 to z.
Negative bounds are needed for single monomials. -/
open Matrix Finset SU8.Radical
noncomputable section
namespace SU8.Weight

abbrev B := ℤ × ℤ

structure Rule (R : Type) [CommRing R] where
  has : B → R → Prop
  zero : ∀ d, has d 0
  one : has 0 1
  add : ∀ {d x y}, has d x → has d y → has d (x+y)
  neg : ∀ {d x}, has d x → has d (-x)
  mul : ∀ {d e x y}, has d x → has e y → has (d+e) (x*y)
  mono : ∀ {d e x}, d ≤ e → has d x → has e x

namespace Rule
variable {R : Type} [CommRing R] {d e : B} {x y : R}
variable (f : Rule R)

theorem sub (h : f.has d x) (k : f.has d y) : f.has d (x-y) := by
  rw [sub_eq_add_neg]
  exact f.add h (f.neg k)

theorem times (h : f.has 0 x) (k : f.has d y) : f.has d (x*y) := by
  simpa only [zero_add] using f.mul h k

theorem nat (n : ℕ) : f.has 0 (n:R) := by
  induction n with
  | zero => simpa using f.zero 0
  | succ n ih => rw [Nat.cast_succ]; exact f.add ih f.one

theorem sum {ι : Type} (s : Finset ι) (x : ι → R) (h : ∀ i ∈ s, f.has d (x i)) :
    f.has d (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact f.zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact f.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {ι : Type} (s : Finset ι) (x : ι → R) (h : ∀ i ∈ s, f.has d (x i)) :
    f.has (s.card • d) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,zero_smul]; exact f.one
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_not_mem hi,add_smul,one_smul,add_comm]
    exact f.mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pow (n : ℕ) (h : f.has d x) : f.has (n • d) (x^n) := by
  induction n with
  | zero => rw [pow_zero,zero_smul];exact f.one
  | succ n ih => rw [pow_succ,add_smul,one_smul];exact f.mul ih h

def extend (q : R) (v : B) (hq : f.has (v+v) q) : Rule (Pair q) where
  has m u := f.has m u.a ∧ f.has (m-v) u.b
  zero m := ⟨f.zero _,f.zero _⟩
  one := ⟨f.one,f.zero _⟩
  add h k := ⟨f.add h.1 k.1,f.add h.2 k.2⟩
  neg h := ⟨f.neg h.1,f.neg h.2⟩
  mul := by
    intro d e x y h k
    refine ⟨f.add (f.mul h.1 k.1) ?_, f.add ?_ ?_⟩
    · simpa only [show v+v+(d-v+(e-v)) = d+e by abel] using f.mul hq (f.mul h.2 k.2)
    · simpa only [show d+(e-v) = d+e-v by abel] using f.mul h.1 k.2
    · simpa only [show d-v+e = d+e-v by abel] using f.mul h.2 k.1
  mono h k := ⟨f.mono h k.1,f.mono ⟨sub_le_sub_right h.1 _,sub_le_sub_right h.2 _⟩ k.2⟩

theorem embed (q : R) (v : B) (hq : f.has (v+v) q) (h : f.has d x) :
    (f.extend q v hq).has d (base q x) := ⟨h,f.zero _⟩

theorem generator (q : R) (v : B) (hq : f.has (v+v) q) :
    (f.extend q v hq).has v (root q) :=
  ⟨f.zero _,by rw [sub_self];exact f.one⟩

variable {n : ℕ}
def mat (d : B) (a : Matrix (Fin n) (Fin n) R) := ∀ i j, f.has d (a i j)

variable {a b : Matrix (Fin n) (Fin n) R}

theorem mat_add (h : f.mat d a) (k : f.mat d b) : f.mat d (a+b) :=
  fun i j => f.add (h i j) (k i j)

theorem mat_sub (h : f.mat d a) (k : f.mat d b) : f.mat d (a-b) :=
  fun i j => f.sub (h i j) (k i j)

theorem mat_transpose (h : f.mat d a) : f.mat d aᵀ := fun i j => h j i

theorem mat_smul (h : f.has d x) (k : f.mat e a) : f.mat (d+e) (x • a) :=
  fun i j => f.mul h (k i j)

theorem mat_mul (h : f.mat d a) (k : f.mat e b) : f.mat (d+e) (a*b) := by
  intro i j
  rw [mul_apply]
  exact f.sum _ _ fun l _ => f.mul (h i l) (k l j)

theorem mat_one : f.mat 0 (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j
  rw [one_apply]
  split
  · exact f.one
  · exact f.zero _

theorem tr (h : f.mat d a) : f.has d a.trace :=
  f.sum _ _ fun i _ => h i i

theorem mat_det (h : f.mat d a) : f.has (n • d) a.det := by
  rw [det_apply']
  apply f.sum
  intro σ _
  have ha : f.has 0 ((Equiv.Perm.sign σ : ℤ) : R) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
    · simpa [he] using f.one
    · simpa [he] using f.neg f.one
  apply f.times ha
  simpa only [card_univ,Fintype.card_fin] using
    f.prod univ (fun i => a (σ i) i) (fun i _ => h _ _)

end Rule
end SU8.Weight
