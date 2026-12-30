import SU8.MatrixArithmetic

/-! Determinants, adjugates and exact unitary tests.
These operations use only fixed-size matrix entries. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Coordinates α] [CommRing α] [Arithmetic α]

theorem Ok.zcast (F : Domain D) (α : Type) [Coordinates α] [CommRing α] [Arithmetic α] (n : ℤ) :
    Ok F (fun _ => (n:α)) := by
  cases n with
  | ofNat n => simpa using Ok.int F α n
  | negSucc n => simpa using (Ok.int F α (n+1)).neg

theorem Ok.det {x : D → Matrix ι ι α} (h : Ok F x) : Ok F (fun d => (x d).det) := by
  simp only [Matrix.det_apply']
  exact Ok.sum Finset.univ
    (v:=fun (s : Equiv.Perm ι) d =>
      ((Equiv.Perm.sign s).val:α) * ∏ i, x d (s i) i)
    (fun s _ => (Ok.zcast F α _).mul (Ok.prod _ (v:=fun i d => x d (s i) i)
      fun i _ => h.cell (s i) i))

theorem Ok.adjugate {n : ℕ} {x : D → Matrix (Fin (n+1)) (Fin (n+1)) α} (h : Ok F x) :
    Ok F (fun d => (x d).adjugate) := by
  apply Ok.matrix
  intro i j
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact ((Ok.one F α).neg.pow _).mul (h.submatrix j.succAbove i.succAbove).det

theorem Ok.isUnitary {x : D → Matrix ι ι ℂ} (h : Ok F x) :
    Test F (fun d => (x d)ᴴ*x d = 1) :=
  (h.adj.mul h).eq (Ok.one F _)

theorem Ok.special {x : D → Matrix ι ι ℂ} (h : Ok F x) :
    Test F (fun d => x d ∈ Matrix.specialUnitaryGroup ι ℂ) := by
  apply (h.isUnitary.and (h.det.eq (Ok.one F ℂ))).congr
  intro d
  rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]

end SU8.SignTable
