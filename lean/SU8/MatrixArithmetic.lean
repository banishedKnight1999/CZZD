import SU8.MatrixCoordinates

/-! Algebraic cost for products, linear combinations,
traces and tensor products of matrices of fixed size. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open Matrix
variable {ι κ σ : Type} [Coordinates α]
variable {a b : D → Matrix ι κ α}

open scoped Kronecker
variable [Ring α] [Arithmetic α]

theorem Ok.mzero (F : Domain D) (ι κ α : Type) [Coordinates α] [Ring α] [Arithmetic α] :
    Ok F (fun _ => (0 : Matrix ι κ α)) := Ok.matrix fun _ _ => Ok.zero F α

theorem Ok.diag [DecidableEq ι] {c : D → ι → α} (h : Ok F c) :
    Ok F (fun d => diagonal (c d)) := by
  apply Ok.matrix
  intro i j
  by_cases e : i = j
  · subst j;simpa using h.entry i
  simpa [diagonal_apply_ne _ e] using Ok.zero F α

theorem Ok.scale {c : D → α} (h : Ok F a) (t : Ok F c) :
    Ok F (fun d => c d • a d) := Ok.matrix fun i j => t.mul (h.cell i j)

theorem Ok.matMul [Fintype κ] {x : D → Matrix κ σ α} (h : Ok F a) (g : Ok F x) :
    Ok F (fun d => a d*x d) := by
  apply Ok.matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Ok.sum _ (v:=fun k d => a d i k * x d k j) (fun k _ => (h.cell i k).mul (g.cell k j))

instance matrixArithmetic [Fintype ι] [DecidableEq ι] : Arithmetic (Matrix ι ι α) where
  zero F := Ok.mzero F ι ι α
  one F := by
    apply Ok.matrix
    intro i j
    by_cases e : i = j
    · subst j;simpa using Ok.one F α
    simpa [one_apply,e] using Ok.zero F α
  add h g := Ok.matrix fun i j => (h.cell i j).add (g.cell i j)
  neg h := Ok.matrix fun i j => (h.cell i j).neg
  mul := Ok.matMul

theorem Ok.trace [Fintype ι] {a : D → Matrix ι ι α} (h : Ok F a) :
    Ok F (fun d => (a d).trace) :=
  Ok.sum _ (v:=fun i d => a d i i) (fun i _ => h.cell i i)

theorem Ok.kron {τ : Type} {x : D → Matrix σ τ α} (h : Ok F a) (g : Ok F x) :
    Ok F (fun d => a d ⊗ₖ x d) :=
  Ok.matrix fun i j => (h.cell i.1 j.1).mul (g.cell i.2 j.2)

end SU8.SignTable
