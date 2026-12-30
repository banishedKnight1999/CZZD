import SU8.ArrayCoordinates

/-! Componentwise equality and conditional selection.
A subtype inherits the same cost as its coordinates once its
defining condition and a default point are available. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open scoped Classical

class Checked (α : Type) [Coordinates α] : Prop where
  eq : ∀ {D} {F : Domain D} {x y : D → α}, Ok F x → Ok F y → Test F (fun d => x d = y d)
  branch : ∀ {D} {F : Domain D} {p : D → Prop} [∀ d, Decidable (p d)] {x y : D → α},
    Test F p → Ok F x → Ok F y → Ok F (fun d => if p d then x d else y d)

variable [Coordinates α] [Coordinates β]

theorem Ok.eq [Checked α] {x y : D → α} (a : Ok F x) (b : Ok F y) :
    Test F (fun d => x d = y d) := Checked.eq a b

theorem Ok.ne [Checked α] {x y : D → α} (a : Ok F x) (b : Ok F y) :
    Test F (fun d => x d ≠ y d) := (a.eq b).not

theorem Ok.branch [Checked α] {p : D → Prop} [∀ d, Decidable (p d)]
    {x y : D → α} (h : Test F p) (a : Ok F x) (b : Ok F y) :
    Ok F (fun d => if p d then x d else y d) := Checked.branch h a b

instance realChecked : Checked ℝ where
  eq a b := a.real.eq b.real
  branch h a b := (Reg.branch h a.real b.real).ok

instance pairChecked [Checked α] [Checked β] : Checked (α × β) where
  eq a b := ((a.fst.eq b.fst).and (a.snd.eq b.snd)).congr fun _ => Prod.ext_iff.symm
  branch h a b := ((Ok.branch h a.fst b.fst).pair
    (Ok.branch h a.snd b.snd)).congr fun _ => by split <;> rfl

instance arrayChecked {ι : Type} [Finite ι] [Checked α] : Checked (ι → α) where
  eq := by
    intro D F x y a b
    exact (Test.univ (w:=fun j d => x d j = y d j)
      (fun j => (a.entry j).eq (b.entry j))).congr fun _ => funext_iff.symm
  branch h a b := Ok.array fun i =>
    (Ok.branch h (a.entry i) (b.entry i)).congr fun _ => by split <;> rfl

instance subCoordinates {p : α → Prop} : Coordinates (Subtype p) where
  check F x := Ok F (fun d => (x d).val)
  substitute g h := h.pull g

theorem Ok.val {p : α → Prop} {x : D → Subtype p} (a : Ok F x) :
    Ok F (fun d => (x d).val) := a

theorem Ok.subtype {p : α → Prop} {x : D → Subtype p} (a : Ok F (fun d => (x d).val)) :
    Ok F x := a

instance subChecked {p : α → Prop} [Checked α] : Checked (Subtype p) where
  eq a b := (a.val.eq b.val).congr fun _ => Subtype.val_injective.eq_iff
  branch h a b := Ok.subtype ((Ok.branch h a.val b.val).congr fun _ => by split <;> rfl)

theorem Solvable.subtype [Solvable α] [Checked α] {p : α → Prop} (z : Subtype p)
    (hz : ∀ {H} (G : Domain H), Ok G (fun _ => z.val))
    (g : ∀ ⦃H : Type⦄ ⦃G : Domain H⦄ ⦃x : H → α⦄, Ok G x → Test G (fun d => p (x d))) :
    Solvable (Subtype p) := by
  let f : α → Subtype p := fun x => if h : p x then ⟨x,h⟩ else z
  refine Solvable.of_surjection f ?_ ?_
  · intro x;exact ⟨x.val,by simp [f,x.property]⟩
  intro H G x h
  apply Ok.subtype
  apply (Ok.branch (g h) h (hz G)).congr
  intro d;by_cases a : p (x d) <;> simp [f,a]

end SU8.SignTable
