import SU8.OrthogonalRates

/-! The dimensions of simultaneous factors add in the bound
on squared speed when their derivative matrices are orthogonal. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def Speed (p d : ℕ) (x : Path ι) :=
  ∀ t, F (x.rate t) ^ 2 ≤ (Fintype.card ι : ℝ) * d / denom p ^ 2

def Traceless (x : Path ι) := ∀ t, (x.body t).trace = 0

variable {x y : Path ι} {z : Path κ}

theorem Traceless.kron (a : Traceless x) (b : Traceless z) : Traceless (x.kron z) := by
  intro t
  rw [Path.body_kron,trace_add,trace_kronecker,trace_kronecker,a,b,zero_mul,mul_zero,add_zero]

theorem Traceless.mul (a : Traceless x) (b : Traceless y) : Traceless (x.mul y) := by
  intro t
  rw [Path.body_mul,trace_add,b,add_zero,trace_mul_cycle,
    (y.unit t).right,Matrix.one_mul,a]

theorem Speed.kron (a : Speed p d x) (b : Speed p e z) (h : Traceless x) :
    Speed p (d+e) (x.kron z) := by
  intro t
  rw [← Path.body_norm,Path.body_kron,tensor_sum (h t),Path.body_norm,Path.body_norm,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (a t) (by positivity))
    (mul_le_mul_of_nonneg_left (b t) (by positivity))).trans_eq (by ring)

theorem rate_frame (x y : Path ι) (t : ℝ) :
    F ((x.mul y).rate t) = F (x.body t + y.space t) := by
  rw [← Path.body_norm,Path.body_mul,← F_right (y.unit t).adj,
    ← F_left (y.unit t)]
  simp only [Path.body,Path.space,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,
    (y.unit t).right,Matrix.one_mul]
  rw [Matrix.mul_assoc _ (y.atTime t) (y.atTime t)ᴴ,(y.unit t).right,Matrix.mul_one]

theorem Speed.mul (a : Speed p d x) (b : Speed p e y)
    (h : ∀ t, ((x.body t)ᴴ * y.space t).trace = 0) : Speed p (d+e) (x.mul y) := by
  intro t
  rw [rate_frame,norm_add (h t),Path.body_norm,Path.space_norm,Nat.cast_add]
  exact (add_le_add (a t) (b t)).trans_eq (by ring)

end SU8.Rounding
