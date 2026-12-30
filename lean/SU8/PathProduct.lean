import SU8.MatrixPath

/-! Products and tensor products of differentiable unitary
paths. Each factor contributes to the velocity in its own frame. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (x y : Path ι) (z : Path κ)

def Path.constant (A : SquareOp ι) (h : Un A) : Path ι :=
  ⟨fun _ => A,fun _ => 0,fun _ _ _ => hasDerivAt_const _ _,fun _ => h⟩

def Path.mul : Path ι where
  atTime t := x.atTime t * y.atTime t
  rate t := x.rate t * y.atTime t + x.atTime t * y.rate t
  der t i j := by
    have h := HasDerivAt.sum (u:=Finset.univ)
      (fun k _ => (x.der t i k).mul (y.der t k j))
    simpa only [Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib] using h
  unit t := (x.unit t).mul (y.unit t)

def Path.kron : Path (ι × κ) where
  atTime t := x.atTime t ⊗ₖ z.atTime t
  rate t := (x.rate t ⊗ₖ z.atTime t) + (x.atTime t ⊗ₖ z.rate t)
  der t i j := (x.der t i.1 j.1).mul (z.der t i.2 j.2)
  unit t := Encoding.unitTensor (x.unit t) (z.unit t)

def Path.body (t : ℝ) := (x.atTime t)ᴴ * x.rate t
def Path.space (t : ℝ) := x.rate t * (x.atTime t)ᴴ

theorem Path.body_norm (t : ℝ) : F (x.body t) = F (x.rate t) :=
  F_left (x.unit t).adj _

theorem Path.space_norm (t : ℝ) : F (x.space t) = F (x.rate t) :=
  F_right (x.unit t).adj _

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem adj_tensor (A : SquareOp ι) (B : SquareOp κ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j
  simp [kroneckerMap_apply,mul_comm]

theorem Path.body_kron (t : ℝ) :
    (x.kron z).body t =
      (x.body t ⊗ₖ (1:SquareOp κ)) + ((1:SquareOp ι) ⊗ₖ z.body t) := by
  simp only [Path.body,Path.kron,adj_tensor,Matrix.mul_add,← mul_kronecker_mul,
    show (x.atTime t)ᴴ * x.atTime t = 1 from x.unit t,
    show (z.atTime t)ᴴ * z.atTime t = 1 from z.unit t]

theorem Path.body_mul (t : ℝ) :
    (x.mul y).body t = (y.atTime t)ᴴ * x.body t * y.atTime t + y.body t := by
  simp only [Path.body,Path.mul,conjTranspose_mul,Matrix.mul_add,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (y.atTime t)ᴴ (x.atTime t)ᴴ (x.atTime t),
    show (x.atTime t)ᴴ * x.atTime t = 1 from x.unit t,Matrix.mul_one]

theorem Path.space_mul (t : ℝ) :
    (x.mul y).space t = x.space t + x.atTime t * y.space t * (x.atTime t)ᴴ := by
  simp only [Path.space,Path.mul,conjTranspose_mul,Matrix.add_mul,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (x.rate t) (y.atTime t) (y.atTime t)ᴴ,(y.unit t).right,Matrix.mul_one]

end SU8.Rounding
