import SU8.RealCoordinates

/-! Ordered substitution and selection in finite products.
Each coordinate is chosen after projecting the feasibility condition
for those still to be chosen. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

variable [Coordinates α] [Coordinates β]

instance pairCoordinates : Coordinates (α × β) where
  check F x := Ok F (fun d => (x d).1) ∧ Ok F (fun d => (x d).2)
  substitute g h := ⟨h.1.pull g,h.2.pull g⟩

theorem Ok.pair {x : D → α} {y : D → β} (a : Ok F x) (b : Ok F y) :
    Ok F (fun d => (x d,y d)) := ⟨a,b⟩

theorem Ok.fst {x : D → α × β} (a : Ok F x) : Ok F (fun d => (x d).1) :=
  (show Ok F (fun d => (x d).1) ∧ Ok F (fun d => (x d).2) from a).1

theorem Ok.snd {x : D → α × β} (a : Ok F x) : Ok F (fun d => (x d).2) :=
  (show Ok F (fun d => (x d).1) ∧ Ok F (fun d => (x d).2) from a).2

theorem Formula.right {p : D → α × β → Prop} (a : Formula F p)
    {H : Type} {G : Domain H} {e : H → D} (t : Change G F e) {x : H → α} (b : Ok G x) :
    Formula G (fun j y => p (e j) (x j,y)) := by
  intro L K z y u v
  exact a (u.then_change t) ((b.pull u).pair v)

theorem Formula.left [Solvable β] {p : D → α × β → Prop} (a : Formula F p) :
    Formula F (fun d x => ∃ y, p d (x,y)) := by
  intro H G e x t b
  exact (a.right t b).exists_test

instance pairSolvable [Solvable α] [Solvable β] : Solvable (α × β) where
  project a := a.left.exists_test.congr fun _ => by simp
  pick t a b := by
    obtain ⟨x,u,h⟩ := a.left.witness t (by simpa using b)
    obtain ⟨y,v,g⟩ := (a.right (Change.refl _) u).witness t h
    exact ⟨_,u.pair v,g⟩

theorem Solvable.of_surjection [Solvable α] (f : α → β) (a : Function.Surjective f)
    (b : ∀ ⦃H : Type⦄ ⦃G : Domain H⦄ ⦃x : H → α⦄, Ok G x → Ok G (fun d => f (x d))) :
    Solvable β := by
  have lift {D : Type} {F : Domain D} {p : D → β → Prop} (h : Formula F p) :
      Formula F (fun d x => p d (f x)) := by
    intro H G e x t v
    exact h t (b v)
  constructor
  · intro D F p h
    exact (lift h).exists_test.congr fun _ => a.exists.symm
  · intro D F p t h g
    obtain ⟨x,u,v⟩ := (lift h).witness t fun d => a.exists.mp (g d)
    exact ⟨_,b u,v⟩

end SU8.SignTable
