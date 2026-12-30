import SU8.RowOrthogonality

/-! A bundle contains distinct active edges. Diagonality lets us
add velocities. Only the active Pauli products can occur in that sum. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def Diag (A : Gate) := ∃ f : T → ℂ, A = diagonal f

theorem Diag.comm {A B : Gate} (h : Diag A) (g : Diag B) : A * B = B * A := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  simp only [diagonal_mul_diagonal,mul_comm]

theorem Diag.mul {A B : Gate} (h : Diag A) (g : Diag B) : Diag (A * B) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨_,diagonal_mul_diagonal _ _⟩

theorem Diag.add {A B : Gate} (h : Diag A) (g : Diag B) : Diag (A+B) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨_,diagonal_add _ _⟩

theorem Diag.scale (e : T ≃ T) (z : ℂ) : Diag (z • mask e) := by
  unfold mask
  exact ⟨_,(diagonal_smul _ _).symm⟩

structure Bundle (p d : ℕ) (A B : Gate) (s : Bool) (edges : List (T ≃ T)) where
  curve : Path T
  ends : Follows curve A B s
  speed : Speed p d curve
  diag : ∀ t, Diag (curve.atTime t)
  vel : ∀ t, Diag (curve.space t)
  span : ∀ t Z, (∀ j ∈ edges, (Zᴴ * mask j).trace = 0) →
    (Zᴴ * curve.space t).trace = 0

def single (p : ℕ) (j : T ≃ T) (x : Circle) :
    Bundle p 1 (eval (edge j x)) (eval (edge j (fCircle p x))) (nCircle x) [j] where
  curve := edgePath j p (circleEquiv x)
  ends := edge_ends j p x
  speed := edge_speed _ _ _
  diag _ := ⟨_,rfl⟩
  vel t := by rw [space_edge];exact Diag.scale _ _
  span t Z h := by
    rw [space_edge,Matrix.mul_smul,trace_smul,h j (by simp),smul_zero]

variable {A A' B B' : Gate} {s r : Bool} {l k : List (T ≃ T)}

theorem Bundle.rest (a : Bundle p d A A' s l) (t : ℝ) :
    a.curve.body t = a.curve.space t := by
  have h := (a.diag t).comm (a.vel t)
  have eq : a.curve.space t * a.curve.atTime t = a.curve.rate t := by
    rw [Path.space,Matrix.mul_assoc,show _ = (1:Gate) from a.curve.unit t,Matrix.mul_one]
  rw [eq] at h
  rw [Path.body,← h,← Matrix.mul_assoc,show _ = (1:Gate) from a.curve.unit t,Matrix.one_mul]

theorem Bundle.space (a : Bundle p d A A' s l) (b : Bundle p e B B' r k) (t : ℝ) :
    (a.curve.mul b.curve).space t = a.curve.space t + b.curve.space t := by
  rw [Path.space_mul,(a.diag t).comm (b.vel t),Matrix.mul_assoc,
    (a.curve.unit t).right,Matrix.mul_one]

end SU8.Rounding
