import SU8.RingCoordinates

/-! Finite matrices and restrictions to specified rows,
columns, and blocks. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open Matrix
variable {ι κ σ : Type} [Coordinates α]
variable {a b : D → Matrix ι κ α}

instance matrixCoordinates : Coordinates (Matrix ι κ α) where
  check F x := ∀ i j, Ok F (fun d => x d i j)
  substitute g h := fun i j => (h i j).pull g

theorem Ok.cell (h : Ok F a) (i : ι) (j : κ) : Ok F (fun d => a d i j) :=
  (show ∀ i j, Ok F (fun d => a d i j) from h) i j

theorem Ok.matrix (h : ∀ i j, Ok F (fun d => a d i j)) : Ok F a := h

instance matrixSolvable [Finite ι] [Finite κ] [Solvable α] :
    Solvable (Matrix ι κ α) := by
  apply Solvable.of_surjection (fun x : ι → κ → α => Matrix.of x) Matrix.of.surjective
  intro H G x h
  exact Ok.matrix fun i j => (h.entry i).entry j

instance matrixChecked [Finite ι] [Finite κ] [Checked α] : Checked (Matrix ι κ α) where
  eq := by
    intro D F x y a b
    apply (Test.univ (w:=fun i d => ∀ j, x d i j = y d i j) (fun i =>
      Test.univ (w:=fun j d => x d i j = y d i j) (fun j => (a.cell i j).eq (b.cell i j)))).congr
    intro d;exact ⟨fun h => Matrix.ext h,fun e => by rw [e];simp⟩
  branch h a b := Ok.matrix fun i j =>
    (Ok.branch h (a.cell i j) (b.cell i j)).congr fun _ => by split <;> rfl

theorem Ok.submatrix {τ : Type} (h : Ok F a) (r : σ → ι) (s : τ → κ) :
    Ok F (fun d => (a d).submatrix r s) := Ok.matrix fun i j => h.cell (r i) (s j)

theorem Ok.transpose (h : Ok F a) : Ok F (fun d => (a d)ᵀ) :=
  Ok.matrix fun i j => h.cell j i

theorem Ok.adj {x : D → Matrix ι κ ℂ} (h : Ok F x) : Ok F (fun d => (x d)ᴴ) :=
  Ok.matrix fun i j => (h.cell j i).conj

theorem Ok.map {f : α → β} [Coordinates β] (h : Ok F a)
    (g : ∀ {z : D → α}, Ok F z → Ok F (fun d => f (z d))) :
    Ok F (fun d => (a d).map f) := Ok.matrix fun i j => g (h.cell i j)

theorem Ok.blocks {τ : Type} {b : D → Matrix ι σ α} {c : D → Matrix τ κ α}
    {e : D → Matrix τ σ α} (ha : Ok F a) (hb : Ok F b) (hc : Ok F c) (he : Ok F e) :
    Ok F (fun d => fromBlocks (a d) (b d) (c d) (e d)) := by
  apply Ok.matrix
  rintro (i|i) (j|j)
  · exact ha.cell i j
  · exact hb.cell i j
  · exact hc.cell i j
  · exact he.cell i j

end SU8.SignTable
