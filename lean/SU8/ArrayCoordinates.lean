import SU8.TupleCoordinates

/-! A fixed finite array is handled in a prescribed index
order. Elimination of the last entries precedes selection of the first. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

variable [Coordinates α] {ι : Type}

instance arrayCoordinates : Coordinates (ι → α) where
  check F x := ∀ j, Ok F (fun d => x d j)
  substitute g h := fun j => (h j).pull g

theorem Ok.entry {x : D → ι → α} (a : Ok F x) (j : ι) : Ok F (fun d => x d j) :=
  (show ∀ j, Ok F (fun d => x d j) from a) j

theorem Ok.array {x : D → ι → α} (a : ∀ j, Ok F (fun d => x d j)) : Ok F x := a

theorem noEntries : Solvable (Fin 0 → α) := by
  let z : Fin 0 → α := Fin.elim0
  have u {D : Type} (F : Domain D) : Ok F (fun _ => z) := Ok.array fun j => Fin.elim0 j
  constructor
  · intro D F p h
    apply (h (Change.refl F) (u F)).congr
    intro d
    exact ⟨fun v => ⟨z,v⟩,fun ⟨y,v⟩ => (Subsingleton.elim y z) ▸ v⟩
  · intro D F p _ _ h
    refine ⟨_,u F,fun d => ?_⟩
    obtain ⟨y,v⟩ := h d
    exact (Subsingleton.elim y z) ▸ v

theorem succEntries (n : ℕ) [Solvable α] [Solvable (Fin n → α)] :
    Solvable (Fin (n+1) → α) := by
  let f : α × (Fin n → α) → (Fin (n+1) → α) := fun w => Fin.cases w.1 w.2
  refine Solvable.of_surjection f ?_ ?_
  · intro x
    exact ⟨(x 0,fun j => x j.succ),by funext j;cases j using Fin.cases <;> simp [f]⟩
  intro H G x h
  apply Ok.array
  intro j
  cases j using Fin.cases with
  | zero => simpa only [f,Fin.cases_zero] using h.fst
  | succ i => simpa only [f,Fin.cases_succ] using h.snd.entry i

theorem finiteEntries (n : ℕ) [Solvable α] : Solvable (Fin n → α) := by
  induction n with
  | zero => exact noEntries
  | succ n ih => exact @succEntries α _ n _ ih

instance arraySolvable [Finite ι] [Solvable α] : Solvable (ι → α) := by
  letI := Fintype.ofFinite ι
  let j := Fintype.equivFin ι
  letI := finiteEntries (α:=α) (Fintype.card ι)
  refine Solvable.of_surjection (fun x : Fin (Fintype.card ι) → α => fun k => x (j k)) ?_ ?_
  · intro x
    exact ⟨fun k => x (j.symm k),by simp⟩
  intro H G x h
  exact Ok.array fun k => h.entry (j k)

end SU8.SignTable
