import SU8.FamilyTransfer
import SU8.IntegerRoots

/-! One integer polynomial contains every real root of a monic
equation with previously computed algebraic coefficients. The
number of coordinates and monomial degrees are fixed. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

open SU8.IsolationDisk
variable {n : ℕ}

def Solutions (S : Stage) {n : ℕ} (c : Fin n → Values S) :=
  Σ i, Σ x : S.In i, {y : ℝ // y = 0 ∨ monicAt (fun j => c j i x) y = 0}

theorem Covers.monic (c : Fin n → Values S) (h : ∀ j, A S (c j)) :
    Covers S (fun i x y => monicAt (fun j => c j i x) y = 0) := by
  by_cases t : Nonempty (Points S)
  · let f : Solutions S c → Points S := fun d => ⟨d.1,d.2.1⟩
    let y : Solutions S c → ℝ := fun d => d.2.2.val
    letI := extension S f
    have a : Nonempty (Solutions S c) := by
      obtain ⟨⟨i,x⟩⟩ := t
      exact ⟨⟨i,x,0,Or.inl rfl⟩⟩
    have b : Scaled (Integers S) y :=
      all_fibers c (fun j => (h j).algebraic) f y a (fun d => d.2.2.property)
    have w (i : S.Shape) (x : S.In i) :
        ∃ σ : (Solutions S c → ℝ) →+* ℝ, Compatible (S:=S) i x σ :=
      ⟨_,in_fiber (f:=f) (⟨i,x,0,Or.inl rfl⟩ : Solutions S c)⟩
    obtain ⟨p,g,v,e⟩ := Circuit.simultaneous b w
    apply (g.covers v).mono
    intro i x z hz
    exact e i x _ (in_fiber (f:=f) (⟨i,x,z,Or.inr hz⟩ : Solutions S c))
  · exact ⟨∅,by simp,fun i x => False.elim (t ⟨i,x⟩)⟩

theorem Covers.first {R : Val S (ℝ → Prop)} (h : Covers S R)
    [∀ i x y, Decidable (R i x y)] (test : ∀ u, A S u → B S (fun i x => decide (R i x (u i x))))
    (unique : ∀ i x y, R i x y ↔ y = r i x) : A S r := by
  classical
  obtain ⟨v,c,e⟩ := h
  have u (s : Finset (Values S)) (b : ∀ y ∈ s, A S y) :
      ∃ f, A S f ∧ ∀ i x, (∃ y ∈ s, y i x = r i x) → f i x = r i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,A.zero S,by simp⟩
    | @insert a s w ih =>
      obtain ⟨f,hf,g⟩ := ih (fun j hj => b _ (Finset.mem_insert_of_mem hj))
      have l := b a (by simp)
      refine ⟨_,A.ite (test a l) l hf,?_⟩
      rintro i x ⟨y,hy,d⟩
      simp only [decide_eq_true_eq,unique]
      split
      · assumption
      next q =>
        exact g i x ⟨y,(Finset.mem_insert.mp hy).resolve_left (fun a => q (a ▸ d)),d⟩
  obtain ⟨f,hf,q⟩ := u v c
  exact hf.congr fun i x => q i x (e _ _ _ ((unique i x _).mpr rfl))

end SU8.Circuit
