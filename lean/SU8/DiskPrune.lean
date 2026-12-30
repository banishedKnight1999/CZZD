import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise

/-! Retain one representative for each matching class. The
comparison may depend on the grid, without needing a decidable
equality instance for an infinite refinement stream. -/
namespace SU8.RootIsolation

variable {α : Type} (f : α → α → Bool)

def prune : List α → List α
  | [] => []
  | x::l =>
    let m := prune l
    if m.any (f x) then m else x::m

theorem prune_sub (l : List α) : (prune f l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x l ih =>
    rw [prune]
    split
    · exact .cons _ ih
    · exact .cons₂ _ ih

theorem prune_pairwise (l : List α) : (prune f l).Pairwise (fun x y => f x y ≠ true) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [prune]
    split
    · exact ih
    next h =>
      exact .cons (fun y hy e => h (List.any_eq_true.mpr ⟨y,hy,e⟩)) ih

theorem prune_mem {x : α} (e : f x x = true) {l : List α} (hx : x ∈ l) :
    ∃ y ∈ prune f l, f x y = true := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [prune]
    rcases List.mem_cons.mp hx with rfl|ht
    · split
      next h => exact List.any_eq_true.mp h
      exact ⟨_,List.mem_cons_self,e⟩
    · obtain ⟨z,hz,h⟩ := ih ht
      refine ⟨z,?_,h⟩
      split
      · exact hz
      · exact List.mem_cons_of_mem _ hz

theorem find_good [Inhabited α] {g : α → Bool} {l : List α}
    (h : ∃ y ∈ l, g y = true) :
    let z := (l.find? g).getD default
    z ∈ l ∧ g z = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : g a = true
    · simp [ha]
    have hm : ∃ y ∈ l, g y = true := by
      obtain ⟨y,hy,e⟩ := h
      exact ⟨y,(List.mem_cons.mp hy).resolve_left (fun r => ha (r ▸ e)),e⟩
    rw [List.find?_cons_of_neg ha]
    exact ⟨List.mem_cons_of_mem _ (ih hm).1,(ih hm).2⟩

end SU8.RootIsolation
