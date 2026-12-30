import SU8.Lexicographic

/-! Select the least admissible joint choice, including
linked signs. The feasible set can depend on the input. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open SU8.Reconstruct
variable {D α β γ κ : Type} {F : Domain D}
variable [Coordinates α] [LinearOrder β] {f : α → β}

def Earliest (f : α → β) (p : α → Prop) (x : α) := p x ∧ ∀ y, p y → f x ≤ f y

omit [Coordinates α] in
theorem Earliest.unique {p : α → Prop} {x y : α} (k : Function.Injective f)
    (a : Earliest f p x) (b : Earliest f p y) : x = y :=
  k (le_antisymm (a.2 y b.1) (b.2 x a.1))

omit [Coordinates α] in
theorem earliest_exists (f : α → β) {p : α → Prop}
    (h : {x | p x}.Finite) (a : ∃ x, p x) : ∃ x, Earliest f p x := by
  classical
  have b : h.toFinset.Nonempty := by simpa [Finset.Nonempty] using a
  obtain ⟨x,u,v⟩ := h.toFinset.exists_min_image f b
  exact ⟨x,h.mem_toFinset.mp u,fun y e => v y (h.mem_toFinset.mpr e)⟩

variable [Solvable α] {p : D → α → Prop}

theorem Formula.earliest (a : Formula F p) (k : Key f) :
    Formula F (fun d => Earliest f (p d)) := by
  intro J G e x t b
  have w : Formula G (fun j y => p (e j) y → f (x j) ≤ f y) := by
    intro L H i y m v
    exact (a (m.then_change t) v).imp (k.le (b.pull m) v)
  exact (a t b).and w.all_test

theorem Formula.least (a : Formula F p) (k : Key f) (s : Selects F)
    (fin : ∀ d, {x | p d x}.Finite) (e : ∀ d, ∃ x, p d x) :
    ∃ x, Ok F x ∧ ∀ d, Earliest f (p d) (x d) :=
  (a.earliest k).witness s (fun d => earliest_exists f (fin d) (e d))

theorem Formula.from_least (a : Formula F p) (k : Key f) (s : Selects F)
    (u : Function.Injective f) {x : D → α} (h : ∀ d, Earliest f (p d) (x d)) : Ok F x :=
  (a.earliest k).unique s fun d _ =>
    ⟨fun v => v.unique u (h d),fun e => e.symm ▸ h d⟩

theorem finite_power (n : ℕ) (hn : 0 < n) (z : ℂ) :
    {w : Circle | w.val^n = z}.Finite := by
  have g : (X ^ n - C z : ℂ[X]) ≠ 0 := by
    intro e
    have j := natDegree_X_pow_sub_C (n:=n) (r:=z)
    rw [e,natDegree_zero] at j;omega
  have h := (finite_setOf_isRoot g).preimage (f:=fun w : Circle => w.val)
    Subtype.val_injective.injOn
  simpa only [preimage_setOf_eq,IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using h

end SU8.SignTable
