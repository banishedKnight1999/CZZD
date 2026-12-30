import SU8.CheckedCoordinates

/-! A fixed finite index is selected by exact comparisons.
Ties and the choice of an unused slot do not change the width. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open scoped Classical
variable [Coordinates α] [Checked α] {ι : Type}

theorem Ok.scan {p : ι → D → Prop} {z : D → α} {y : ι → D → α} (s : Finset ι)
    (base : ∃ f : D → α, Ok F f) (a : ∀ j, Test F (p j)) (b : ∀ j, Ok F (y j))
    (e : ∀ d j, p j d → y j d = z d) :
    ∃ f, Ok F f ∧ ∀ d, (∃ j ∈ s, p j d) → f d = z d := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f,h⟩ := base
    exact ⟨_,h,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,h,u⟩ := ih
    refine ⟨_,Ok.branch (a i) (b i) h,?_⟩
    rintro d ⟨j,v,w⟩
    split
    next t => exact e d i t
    next t => exact u d ⟨j,(Finset.mem_insert.mp v).resolve_left (by rintro rfl;contradiction),w⟩

theorem Ok.select [Fintype ι] [Nonempty ι] {i : D → ι} {y : ι → D → α}
    (a : ∀ j, Test F (fun d => i d = j)) (b : ∀ j, Ok F (y j)) :
    Ok F (fun d => y (i d) d) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  obtain ⟨f,h,v⟩ := Ok.scan (p:=fun j d => i d = j) (z:=fun d => y (i d) d)
    Finset.univ ⟨_,b j⟩ a b (fun d _ e => congrArg (fun k => y k d) e.symm)
  exact h.congr fun d => v d ⟨i d,Finset.mem_univ _,rfl⟩

end SU8.SignTable
