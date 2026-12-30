import SU8.PathSpeed
import SU8.SphereTouch

/-! Carry a sign through the matrix products by exclusive or.
A sign change of any factor affects the entire row. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
structure Follows (v : Path ι) (X Y : SquareOp ι) (s : Bool) : Prop where
  start : v.atTime 0 = flag s • X
  finish : v.atTime 1 = Y

variable {u v : Path ι} {w : Path κ} {A A' B B' : SquareOp ι} {C C' : SquareOp κ}
  {s t : Bool}

theorem Follows.kron (h : Follows v A A' s) (g : Follows w C C' t) :
    Follows (v.kron w) (A ⊗ₖ C) (A' ⊗ₖ C') (s ^^ t) := by
  constructor
  · simp only [Path.kron,h.start,g.start,smul_kronecker,kronecker_smul,smul_smul,flag_product,mul_comm (flag t) (flag s)]
  simp only [Path.kron,h.finish,g.finish]

theorem Follows.mul (h : Follows u A A' s) (g : Follows v B B' t) :
    Follows (u.mul v) (A*B) (A'*B') (s ^^ t) := by
  constructor
  · simp only [Path.mul,h.start,g.start,Matrix.smul_mul,Matrix.mul_smul,smul_smul,flag_product,mul_comm (flag t) (flag s)]
  simp only [Path.mul,h.finish,g.finish]

structure Close (m : ℝ) (A B : SquareOp ι) (s : Bool) : Prop where
  left : Un (flag s • A)
  right : Un B
  err : F (B - flag s • A) ≤ m

theorem Follows.close (h : Follows v A A' s) (q : Speed p d v) :
    Close (Real.sqrt ((Fintype.card ι:ℝ) * d / denom p ^ 2)) A A' s := by
  rw [← h.finish]
  refine ⟨h.start ▸ v.unit 0,v.unit 1,?_⟩
  rw [← h.start]
  exact (Real.le_sqrt (F_nonneg _) (by positivity)).mpr (v.distance q)

theorem Close.mul {m n : ℝ} (h : Close m A A' s) (g : Close n B B' t) :
    Close (m+n) (A*B) (A'*B') (s ^^ t) := by
  have e : flag (s ^^ t) • (A*B) = (flag s • A) * (flag t • B) := by
    rw [flag_product,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  refine ⟨e.symm ▸ h.left.mul g.left,h.right.mul g.right,?_⟩
  rw [e]
  apply (F_tri _ (flag s • A * B') _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub,F_right g.right,F_left h.left]
  exact add_le_add h.err g.err

theorem Close.constant (h : Un A) : Close 0 A A false :=
  ⟨by simpa [flag] using h,h,by simp [flag,F]⟩

end SU8.Rounding
